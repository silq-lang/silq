#!/bin/bash

VERSION=$(cat version-ldc.txt)
WASI_SDK_VERSION=$(cat version-wasi-sdk.txt)

if [[ "$OSTYPE" == "linux-gnu" ]]; then
    NAME="ldc2-$VERSION-linux-x86_64"
    WASI_SDK="wasi-sdk-$WASI_SDK_VERSION-x86_64-linux"
elif [[ "$OSTYPE" == "darwin"* ]]; then
    NAME="ldc2-$VERSION-osx-universal"
    WASI_SDK="wasi-sdk-$WASI_SDK_VERSION-$(uname -m)-macos"
fi

if [ -d "$NAME" ]; then
    LDMD="./$NAME/bin/ldmd2";
else
    LDMD="ldmd2"
fi

# LDC links with the clang it finds in the PATH
if [ -d "$WASI_SDK" ]; then
    PATH="$PWD/$WASI_SDK/bin:$PATH"
fi

# release build (the default stack of 1 MB is too small for some programs)
$LDMD -mtriple=wasm32-unknown-wasip1 -O -inline -J. -Jlibrary *.d ast/*.d util/*.d -ofsilq.wasm -L-z -Lstack-size=10000000 -L--strip-debug "$@"
