import asyncio
import socket
import sys

HOST = "127.0.0.1"


async def forward(src, dst):
    loop = asyncio.get_running_loop()
    buffer = memoryview(bytearray(32 * 1024))
    while size := await loop.sock_recv_into(src, buffer):
        await loop.sock_sendall(dst, buffer[:size])
    dst.shutdown(socket.SHUT_WR)


async def relay(client, port):
    with client, socket.socket() as server:
        client.setblocking(False)
        server.setblocking(False)
        await asyncio.get_running_loop().sock_connect(server, (HOST, port))
        async with asyncio.TaskGroup() as tasks:
            tasks.create_task(forward(client, server))
            await forward(server, client)


async def main(port, count):
    with socket.socket() as listener:
        listener.setblocking(False)
        listener.bind((HOST, 0))
        listener.listen()
        print(listener.getsockname()[1], flush=True)
        loop = asyncio.get_running_loop()
        async with asyncio.TaskGroup() as tasks:
            for _ in range(count):
                client, _ = await loop.sock_accept(listener)
                tasks.create_task(relay(client, port))


if __name__ == "__main__":
    asyncio.run(main(int(sys.argv[1]), int(sys.argv[2])))
