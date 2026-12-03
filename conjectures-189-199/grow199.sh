#!/bin/bash
# Grow the class "connected, no induced tree on K+1 vertices" from N=NSTART to NEND and run the 199 check.
# Build first (from this folder):  gcc -O2 -march=native -o tk ../search/tk.c ; gcc -O2 -march=native -o t199 t199.c
# Start:  echo 0 > k${K}_1.txt ; ./grow199.sh 4 2 12
K=$1; for N in $(seq $2 $3); do P=k${K}_$((N-1)).txt
  split -n l/2 -d $P sh${K}_
  ./tk gen $K $N sh${K}_00 > raw${K}_a & ./tk gen $K $N sh${K}_01 > raw${K}_b & wait
  sort -u -S 2G -T . raw${K}_a raw${K}_b > k${K}_$N.txt; rm raw${K}_a raw${K}_b sh${K}_0*
  echo "$(date +%T) K=$K N=$N class $(wc -l < k${K}_$N.txt)"
  ./t199 $N k${K}_$N.txt 2>&1 | tail -3
done
