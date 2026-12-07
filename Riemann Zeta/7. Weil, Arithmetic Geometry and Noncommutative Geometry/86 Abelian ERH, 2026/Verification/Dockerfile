FROM ubuntu:24.04
ARG DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git python3 zstd unzip xz-utils make gcc g++ libc6-dev elan && rm -rf /var/lib/apt/lists/*
RUN curl --fail --location --retry 4 https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst -o /tmp/lean.tar.zst && \
    echo '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  /tmp/lean.tar.zst' | sha256sum --check - && \
    tar --zstd -xf /tmp/lean.tar.zst -C /opt && rm /tmp/lean.tar.zst && \
    elan toolchain link leanprover/lean4:v4.36.0 /opt/lean-4.36.0-linux
ENV PATH=/opt/lean-4.36.0-linux/bin:$PATH
CMD ["sleep", "infinity"]
