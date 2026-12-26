#!/bin/sh
# Run one command against a private Weston socket. The command owns the
# exit status. Weston can return success after its child command fails.
set -eu

backend=headless
if [ "${1:-}" = "--x11" ]; then
    backend=x11
    shift
fi
if [ "$#" -eq 0 ]; then
    echo "Usage: $0 [--x11] command [arguments ...]" >&2
    exit 2
fi

XDG_RUNTIME_DIR=$(mktemp -d)
export XDG_RUNTIME_DIR
export WAYLAND_DISPLAY=view-test
weston --backend="$backend" --renderer=pixman --shell=kiosk --no-config \
    --socket="$WAYLAND_DISPLAY" --idle-time=0 &
compositor=$!
cleanup() {
    kill "$compositor" 2>/dev/null || true
    wait "$compositor" 2>/dev/null || true
    rmdir "$XDG_RUNTIME_DIR"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

attempt=0
while [ ! -S "$XDG_RUNTIME_DIR/$WAYLAND_DISPLAY" ]; do
    if ! kill -0 "$compositor" 2>/dev/null || [ "$attempt" -ge 150 ]; then
        echo "Weston did not create a Wayland socket" >&2
        exit 1
    fi
    attempt=$((attempt + 1))
    sleep 0.1
done
export QT_QPA_PLATFORM=wayland
"$@"
