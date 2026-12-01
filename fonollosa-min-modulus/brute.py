import itertools,sys
def valid(A,N):
    n=len(A); S=sum(A)%N
    for m in itertools.combinations_with_replacement(A,n):
        if sum(m)%N==S and sorted(m)!=sorted(A): return False
    return True
def count(n,N):
    return sum(1 for rest in itertools.combinations(range(1,N),n-1) if valid((0,)+rest,N))
if __name__=="__main__":
 for n,N in [(3,5),(3,6),(3,9),(4,11),(4,12),(4,15),(4,17),(5,27),(5,28),(5,31)]:
  print(n,N,count(n,N))
