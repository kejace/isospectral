"""Tables of the two covers (Table 2 of the paper) and of the double cover of X1 given by thetaA."""
X1x=[1,0,4,6,2,8,3,11,5,14,15,7,18,19,9,10,22,23,12,13,27,29,16,17,31,33,30,20,37,21,26,24,41,25,42,38,43,28,35,46,47,32,34,36,45,44,39,40]
X1y=[2,3,5,7,6,9,10,12,13,0,16,17,1,20,19,21,4,24,25,26,28,30,31,18,32,34,35,36,8,38,39,40,11,27,23,14,44,41,45,15,46,47,29,37,33,42,22,43]
X2x=[1,0,4,6,2,8,3,11,5,14,15,7,18,19,9,10,22,23,12,13,24,28,16,17,20,31,33,35,21,37,39,25,41,26,36,27,34,29,45,30,46,32,43,42,47,38,40,44]
X2y=[2,3,5,7,6,9,10,12,13,0,16,17,1,20,19,21,4,24,25,26,27,29,28,18,30,32,34,8,36,38,11,40,23,42,14,37,43,44,15,35,33,46,31,22,39,41,47,45]
tx={24,31,35,38}; ty={4,14,16,23,34,35,40,42,43,45,46,47}
def dbl(P,t): return [P[p%48]+48*((p//48)^(p%48 in t)) for p in range(96)]
D1x,D1y=dbl(X1x,tx),dbl(X1y,ty)
if __name__=="__main__":
    enc=lambda T:sum(v<<(8*i) for i,v in enumerate(T))
    for n,T in [("tabDx",D1x),("tabDy",D1y),("tabEx",X2x),("tabEy",X2y)]:
        k=len(T); assert sorted(T)==list(range(k))
        print(f"def {n} : ℕ := {hex(enc(T))}")
    for X,Y in((D1x,D1y),(X2x,X2y)):
        k=len(X)
        assert all(X[X[p]]==p and Y[Y[Y[Y[p]]]]==p for p in range(k))
        for p in range(k):
            q=p
            for _ in range(6): q=Y[X[q]]
            assert q==p
