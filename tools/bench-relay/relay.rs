use std::{env, io, net::Ipv4Addr};
use tokio::{
    io::copy_bidirectional_with_sizes,
    net::{TcpListener, TcpStream},
    runtime::Runtime,
    task::JoinSet,
};

const BUFFER: usize = 32 * 1024;

async fn relay(mut client: TcpStream, port: u16) -> io::Result<()> {
    let mut server = TcpStream::connect((Ipv4Addr::LOCALHOST, port)).await?;
    copy_bidirectional_with_sizes(&mut client, &mut server, BUFFER, BUFFER).await?;
    Ok(())
}

async fn run() -> io::Result<()> {
    let mut args = env::args().skip(1);
    let port = args.next().unwrap().parse().unwrap();
    let count: usize = args.next().unwrap().parse().unwrap();
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).await?;
    println!("{}", listener.local_addr()?.port());

    let mut tasks = JoinSet::new();
    for _ in 0..count {
        let (client, _) = listener.accept().await?;
        tasks.spawn(relay(client, port));
    }
    while let Some(result) = tasks.join_next().await {
        result??;
    }
    Ok(())
}

fn main() -> io::Result<()> {
    Runtime::new()?.block_on(run())
}
