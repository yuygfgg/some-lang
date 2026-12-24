// Run both ends of a loopback transfer. The relay only sees a TCP byte stream.
package main

import (
	"bytes"
	"crypto/ed25519"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"encoding/binary"
	"flag"
	"fmt"
	"io"
	"log"
	"math/big"
	"net"
	"sync"
	"time"
)

var (
	connections = flag.Int("connections", 1, "number of persistent connections")
	size        = flag.Int("size", 16384, "application bytes per block")
	echo        = flag.Bool("echo", false, "wait for one reply per block")
	plain       = flag.Bool("plain", false, "use plain TCP")
	warmup      = flag.Duration("warmup", time.Second, "warm-up interval")
	duration    = flag.Duration("duration", 3*time.Second, "measurement interval")
)

func check(err error) {
	if err != nil {
		log.Fatal(err)
	}
}

func configs() (*tls.Config, *tls.Config) {
	public, key, err := ed25519.GenerateKey(rand.Reader)
	check(err)
	cert := &x509.Certificate{
		SerialNumber: big.NewInt(1),
		DNSNames:     []string{"localhost"},
		NotBefore:    time.Now().Add(-time.Minute),
		NotAfter:     time.Now().Add(time.Hour),
	}
	der, err := x509.CreateCertificate(rand.Reader, cert, cert, public, key)
	check(err)
	leaf, err := x509.ParseCertificate(der)
	check(err)
	roots := x509.NewCertPool()
	roots.AddCert(leaf)
	client := &tls.Config{
		MinVersion: tls.VersionTLS13, RootCAs: roots, ServerName: "localhost",
		DynamicRecordSizingDisabled: true,
	}
	server := &tls.Config{
		MinVersion:                  tls.VersionTLS13,
		Certificates:                []tls.Certificate{{Certificate: [][]byte{der}, PrivateKey: key}},
		DynamicRecordSizingDisabled: true,
	}
	return client, server
}

type stream interface {
	net.Conn
	CloseWrite() error
}

type pair struct {
	client, server           stream
	pending                  chan struct{}
	sent, received, measured uint64
}

type interval struct {
	start, end time.Time
}

// Only the receiver of the last leg counts completions.
func (w interval) record(p *pair) {
	if now := time.Now(); !now.Before(w.start) && now.Before(w.end) {
		p.measured++
	}
}

func (p *pair) send(block []byte, w interval) {
	defer p.client.Close()
	reply := make([]byte, len(block))
	for time.Now().Before(w.end) {
		if !*echo {
			p.pending <- struct{}{}
		}
		binary.LittleEndian.PutUint64(block, p.sent)
		_, err := p.client.Write(block)
		check(err)
		p.sent++
		if *echo {
			_, err = io.ReadFull(p.client, reply)
			check(err)
			if !bytes.Equal(reply, block) {
				log.Fatal("incorrect echo")
			}
			w.record(p)
		}
	}
	check(p.client.CloseWrite())
	if n, err := p.client.Read(reply); n != 0 || err != io.EOF {
		log.Fatalf("expected EOF, got %d bytes and %v", n, err)
	}
}

func (p *pair) receive(expected []byte, w interval) {
	defer p.server.Close()
	block := make([]byte, len(expected))
	for {
		_, err := io.ReadFull(p.server, block)
		if err == io.EOF {
			return
		}
		check(err)
		binary.LittleEndian.PutUint64(expected, p.received)
		if !bytes.Equal(block, expected) {
			log.Fatal("incorrect block or sequence number")
		}
		p.received++
		if *echo {
			_, err = p.server.Write(block)
			check(err)
		} else {
			w.record(p)
			<-p.pending
		}
	}
}

func connect() []pair {
	loopback := net.IPv4(127, 0, 0, 1)
	listener, err := net.ListenTCP("tcp4", &net.TCPAddr{IP: loopback})
	check(err)
	defer listener.Close()
	fmt.Println(listener.Addr().(*net.TCPAddr).Port)
	var port int
	_, err = fmt.Scanln(&port)
	check(err)

	// Pair each dial with its upstream accept before opening the next tunnel.
	clientConfig, serverConfig := configs()
	pairs := make([]pair, *connections)
	var handshakes sync.WaitGroup
	for i := range pairs {
		client, err := net.DialTCP("tcp4", nil, &net.TCPAddr{IP: loopback, Port: port})
		check(err)
		server, err := listener.AcceptTCP()
		check(err)
		if *plain {
			pairs[i] = pair{client: client, server: server}
		} else {
			c, s := tls.Client(client, clientConfig), tls.Server(server, serverConfig)
			handshakes.Go(func() { check(c.Handshake()) })
			handshakes.Go(func() { check(s.Handshake()) })
			pairs[i] = pair{client: c, server: s}
		}
	}
	handshakes.Wait()
	return pairs
}

func main() {
	flag.Parse()
	if *connections < 1 || *size < 8 || *warmup < 0 || *duration <= 0 {
		log.Fatal("invalid load parameters")
	}
	pairs := connect()
	var tasks sync.WaitGroup
	var w interval
	ready := make(chan struct{})
	for i := range pairs {
		p := &pairs[i]
		// Bound queued data across both TCP hops to 256 KiB per stream.
		p.pending = make(chan struct{}, 16)
		block := make([]byte, *size)
		rand.Read(block)
		expected := bytes.Clone(block)
		tasks.Go(func() { <-ready; p.send(block, w) })
		tasks.Go(func() { <-ready; p.receive(expected, w) })
	}
	w.start = time.Now().Add(*warmup)
	w.end = w.start.Add(*duration)
	close(ready)
	tasks.Wait()
	var total uint64
	active := 0
	for _, p := range pairs {
		if p.sent != p.received || p.sent == 0 {
			log.Fatalf("sent %d, received %d, measured %d", p.sent, p.received, p.measured)
		}
		if p.measured != 0 {
			active++
		}
		total += p.measured
	}
	fmt.Println(total, active)
}
