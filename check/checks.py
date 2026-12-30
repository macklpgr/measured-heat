"""Deterministic checks of finite identities. Run from the repository root."""
from itertools import product
from math import log, ceil, sqrt, comb
import numpy as np
from numpy.linalg import norm, eigvalsh
from scipy.linalg import expm
from scipy.optimize import brentq

rng = np.random.default_rng(3123026)
tol = 2e-10

def heat():
    discrete, continuous = [], []
    for k in range(96):
        n = k % 9 + 3
        M = rng.exponential(size=(n,n))
        if k % 2:
            M = np.diag(np.diag(M,1),1)
        B = M + M.T
        B /= norm(B,2)
        f,g = rng.random((2,n))
        if k % 3: f,g = np.eye(n)[[0,-1]]
        f,g = f/norm(f),g/norm(g)
        a = f.copy()
        u = []
        for j in range(25):
            u.append(a@g)
            a = B@a
        for t in range(2,23):
            if u[t] == 0: continue
            s = -log(u[t])
            discrete.append(min(u[t-2]/u[t]-max(0,1-s/((t-1)*log(2)))**2,
                                u[t+2]/u[t]-np.exp(-2*s/t)))
        A = B-np.eye(n)
        for t in [.6,1.,2.,4.,8.,16.]:
            y = expm(t*A)@f
            z = g@y
            s, ds = -log(z), -(g@A@y)/z
            dds = ds**2-(g@A@A@y)/z
            continuous.append(min(s-abs(t*ds),s-t*ds-t*t*dds))
    print(f"Heat • {len(discrete)} discrete, {len(continuous)} continuous tests. Worst shortfall {max(0.,-min(discrete+continuous)):.2g}")
    assert min(discrete+continuous)>-tol


if __name__ == '__main__':
    heat()
