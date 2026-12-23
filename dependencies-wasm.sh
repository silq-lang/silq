#!/bin/bash

# LDC, which builds for WebAssembly with an add-on and the WASI SDK
./dependencies-release.sh

VERSION=$(cat version-ldc.txt)
WASI_SDK_VERSION=$(cat version-wasi-sdk.txt)

if [[ "$OSTYPE" == "linux-gnu" ]]; then
    NAME="ldc2-$VERSION-linux-x86_64"
    WASI_SDK="wasi-sdk-$WASI_SDK_VERSION-x86_64-linux"
    WASI_SDK_SUM="409098e7a2fb571900238e7a81ac0b85"
elif [[ "$OSTYPE" == "darwin"* ]]; then
    NAME="ldc2-$VERSION-osx-universal"
    if [[ "$(uname -m)" == "arm64" ]]; then
        WASI_SDK="wasi-sdk-$WASI_SDK_VERSION-arm64-macos"
        WASI_SDK_SUM="ea33640b0e27c209620ed26146bb6db0"
    else
        WASI_SDK="wasi-sdk-$WASI_SDK_VERSION-x86_64-macos"
        WASI_SDK_SUM="42539ada50e49476c0389fe232c925e8"
    fi
fi

if [ ! -d "$NAME" ]; then
    exit 1
fi

# download LINK SUM
download() {
    FILE=$(basename "$1")
    SUM1="$2  $FILE"
    wget -nc "$1"
    SUM2=$(md5sum "$FILE")
    if [[ $SUM1 != "$SUM2" ]]; then
        echo "ERROR: md5 sum mismatch"
        echo "EXPECTED: $SUM1"
        echo "GOT: $SUM2"
        exit 1
    fi
}

if [ ! -d "$NAME/lib-wasip1-wasm32" ]; then
    download "https://github.com/ldc-developers/ldc/releases/download/v$VERSION/ldc2-$VERSION-addon-wasi.tar.xz" \
        "f32feb366321d35d743cbc18d734ec68"
    tar -xf "$FILE" -C "$NAME"
fi

if [ ! -d "$WASI_SDK" ]; then
    download "https://github.com/WebAssembly/wasi-sdk/releases/download/wasi-sdk-${WASI_SDK_VERSION%.*}/$WASI_SDK.tar.gz" \
        "$WASI_SDK_SUM"
    tar -xf "$FILE"
fi
