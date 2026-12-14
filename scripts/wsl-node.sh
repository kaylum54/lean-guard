set -e
cd ~
if [ ! -x ~/node/bin/node ]; then
  curl -fsSL https://nodejs.org/dist/v24.12.0/node-v24.12.0-linux-x64.tar.xz -o node.tar.xz
  mkdir -p node && tar -xJf node.tar.xz -C node --strip-components=1 && rm node.tar.xz
fi
~/node/bin/node --version
