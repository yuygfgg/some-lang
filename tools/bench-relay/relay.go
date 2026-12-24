package main

import (
	"fmt"
	"io"
	"log"
	"net"
	"os"
	"strconv"
	"sync"
)

func check(err error) {
	if err != nil {
		log.Fatal(err)
	}
}

func forward(src, dst *net.TCPConn) {
	// Hide ReaderFrom and WriterTo so all relays copy through user space.
	_, err := io.CopyBuffer(struct{ io.Writer }{dst}, struct{ io.Reader }{src}, make([]byte, 32*1024))
	check(err)
	check(dst.CloseWrite())
}

func relay(client *net.TCPConn, target *net.TCPAddr) {
	defer client.Close()
	server, err := net.DialTCP("tcp4", nil, target)
	check(err)
	defer server.Close()
	check(client.SetNoDelay(false))
	check(server.SetNoDelay(false))

	var upload sync.WaitGroup
	upload.Go(func() { forward(client, server) })
	forward(server, client)
	upload.Wait()
}

func main() {
	port, err := strconv.Atoi(os.Args[1])
	check(err)
	count, err := strconv.Atoi(os.Args[2])
	check(err)
	host := net.IPv4(127, 0, 0, 1)
	target := &net.TCPAddr{IP: host, Port: port}
	listener, err := net.ListenTCP("tcp4", &net.TCPAddr{IP: host})
	check(err)
	defer listener.Close()
	fmt.Println(listener.Addr().(*net.TCPAddr).Port)

	var tasks sync.WaitGroup
	for range count {
		client, err := listener.AcceptTCP()
		check(err)
		tasks.Go(func() { relay(client, target) })
	}
	tasks.Wait()
}
