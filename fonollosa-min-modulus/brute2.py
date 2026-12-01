import itertools,sys
from brute import valid
n,N=int(sys.argv[1]),int(sys.argv[2])
print(n,N,sum(1 for rest in itertools.combinations(range(1,N),n-1) if valid((0,)+rest,N)))
