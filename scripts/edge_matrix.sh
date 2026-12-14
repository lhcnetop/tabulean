#!/bin/bash
# Matriz de casos de borda do escritor (ver edge_matrix.py).  uso: edge_matrix.sh PY PASTA
PYTHONIOENCODING=utf-8 exec "$1" -I "$(dirname "$0")/edge_matrix.py" "$2"
