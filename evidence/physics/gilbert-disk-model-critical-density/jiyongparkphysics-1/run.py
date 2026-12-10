"""A streamed three-neighbour comparison for the unit-range planar Gilbert graph.

Geometry, increasing-event and Poisson CDF primitives adapted from thomasharvey94,
Apache-2.0, open-math-agents PR 241947, blob 0e7fc92d2d2cadb86afb1a27fdd31a7a17943f35.
"""
from fractions import Fraction as Q
import json
import math
import os

# The official runner provides one CPU. Avoid oversubscribing it in the
# exact histogram and moment contractions.
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np

UNIT=10**8
PROB=10**6
MASS=10**11
SQRT3LO=Q(1732050807568877,10**15)
SQRT3HI=Q(1732050807568878,10**15)



def mesh(n):
    # Centroids in the oblique basis of two neighboring hexagon vertices,
    # in units of 1/(3*n). Every small triangle has the same area.
    sector = [(3*i+s,3*j+s) for i in range(n) for j in range(n-i)
              for s in (1,2) if s==1 or i+j+1<n]
    points = []
    for _ in range(6):
        points.extend(sector)
        sector = [(-b,a+b) for a,b in sector]
    assert len(set(points)) == len(points) == 6*n*n
    return np.array(points, dtype=np.int64)


def occupancy(x):
    # Alternating series; after the first term the magnitudes decrease.
    assert 0<=x<=2
    term=total=Q(1)
    for k in range(1,17):
        term *= -x/k
        total += term
    left=1-total
    right=left+term*x/17
    return (UNIT*left).__floor__(), (UNIT*right).__ceil__()


def exp_bounds(z):
    assert 0 <= z <= 2
    term = total = Q(1)
    for j in range(1,17):
        term *= -z/j
        total += term
    return total-term*z/17, total


def upsets(dim):
    masks = [0, 1]
    for k in range(dim):
        masks = [a | (b << (1 << k)) for a in masks for b in masks if a & ~b == 0]
    return masks


def axes(lower, bins):
    labels=[]
    levels=[]
    for row,gran in zip(lower,bins):
        raw=row*gran//UNIT
        unique, idx=np.unique(raw,return_inverse=True)
        labels.append(idx)
        levels.append(np.array([int(min(row[idx==j]))*PROB//UNIT for j in range(len(unique))],dtype=np.int64))
    shape=tuple(map(len,levels))
    return np.ravel_multi_index(labels,shape),levels,shape


def prefix(counts,shape):
    a=counts.reshape(shape)
    for i in range(len(shape)):
        a=np.cumsum(a,axis=i)
    return a


def atoms(cdf,levels):
    """The two positive contractions are integration over a failure threshold and omission."""
    leaves=[cdf]
    for values in reversed(levels):
        widths=np.diff(np.append(values,PROB))
        leaves=[v for a in leaves for v in (a[...,-1],a@widths//PROB)]
    # Moment indexed by the bit mask of coordinates required to fail.
    mass=np.array(leaves,dtype=np.int64)
    # Mobius inversion: exact zero-set probabilities from its upper probabilities.
    for bit in range(len(levels)):
        for s in range(1<<len(levels)):
            if s & (1<<bit)==0: mass[s]-=mass[s|(1<<bit)]
    return mass[::-1]


def geometry(k, m, d):
    assert m % k == 0
    coarse = mesh(k)
    f = m // k
    assert f*f <= 255 and 3*(20*m)**2 < 2**62
    idx = {tuple(row): i for i, row in enumerate(coarse.tolist())}
    mirror = np.array([idx[-x-y, y] for x, y in coarse.tolist()])
    assert np.array_equal(mirror[mirror], np.arange(len(coarse)))
    reps, orbit = np.unique(np.minimum(np.arange(len(coarse)), mirror), return_inverse=True)
    orientation = np.where(coarse[:, 0] % 3 == 1, 1, -1)
    target = coarse + np.array([3*k, -6*k])
    # Inverting about the source centroid turns a downward source into
    # an upward one. Only the relative orientation of the target remains.
    bound = int(np.max(np.maximum(abs(target.max(0)-coarse.min(0)),
                                   abs(target.min(0)-coarse.max(0)))))
    offsets = [(3*i+s-f, 3*j+s-f, 1 if s == 1 else -1)
               for i in range(f) for j in range(f-i) for s in (1,2)
               if s == 1 or i+j+1 < f]
    assert len(offsets) == f*f
    a, b = d.numerator, d.denominator
    radius = 3*m*b
    inner = 3*(radius - 2*a*f)**2 // (a*a)
    outer = 3*(radius + a*f)**2 // (a*a)
    edge = 3*radius**2 // (a*a)
    assert radius > 2*a*f
    def norm(x,y):
        return x*x + x*y + y*y
    y = np.arange(-bound,bound+1,dtype=np.int64)*f
    table = np.empty((2,2*bound+1,2*bound+1),dtype=np.uint8)
    for dx in range(-bound,bound+1):
        x = dx*f
        dist = norm(x,y)
        boundary = (dist > inner) & (dist <= outer)
        ys = y[boundary]
        inside = np.where(dist <= inner, f*f, 0)
        for t, sense in enumerate((-1,1)):
            count = np.zeros(len(ys), dtype=np.uint8)
            for ox, oy, face in offsets:
                fine_sense = sense*face
                good = np.ones(len(ys), dtype=bool)
                for vx,vy in ((-1,-1),(2,-1),(-1,2)):
                    u = x+sense*ox-f*vx
                    v = ys+sense*oy-f*vy
                    extreme = np.maximum(np.maximum(fine_sense*u,fine_sense*v),
                                         -fine_sense*(u+v))
                    good &= norm(u,v)+3+3*extreme <= edge
                count += good
            row = table[t,dx+bound]
            row[:] = inside
            row[boundary] = count

    return coarse, orientation, target, table, bound, reps, orbit

def masks(ctx,k,m,parts,params,indices):
    coarse, orientation, target, table, bound, reps, orbit = ctx
    N=6*m*m
    den=3*k
    sbase=1000*den**2
    assert 0<parts<=255 and 3*(20*m)**2 < 2**62
    y=coarse[:,1]
    t=2*coarse[:,0]+y
    a,b,minimum,cside,cparent,steep,c2=params
    result=np.empty((len(indices),len(coarse)),dtype=np.uint16)
    for row,g in enumerate(indices):
        p=reps[g]
        delta=orientation[p]*(target-coarse[p])+bound
        direction=(orientation==orientation[p]).astype(np.intp)
        count=table[direction,delta[:,0],delta[:,1]]
        fraction=Q(int(count.sum()),N)-Q(65,100)
        center=int((a+b*fraction+c2*fraction**2)*den**2)
        cost=(1000*y+cside*np.abs(t))*den+cparent*t[p]*t
        assert np.abs(cost-center).max()<12*sbase
        assert parts*(12000*12*sbase+1000*sbase)<2**62
        weights=np.clip(parts*(sbase*1000-steep*(cost-center))//(sbase*1000),
                        (parts*minimum+999)//1000,parts)
        assert int(count.max())*parts<65536
        result[row]=count*weights
    return result
def verify_upper(k,m,d,lam,binsets,params,parts=24,retain=Q(1,2)):

    assert 0<d and 4*d*d<3 and 0<lam and SQRT3LO**2<3<SQRT3HI**2
    assert PROB*MASS<2**63 and MASS*1024<2**63
    ctx=geometry(k,m,d)
    reps,orbit=ctx[-2:]
    pop=np.empty(len(reps),dtype=np.int64)
    for start in range(0,len(reps),24):
        ids=range(start,min(start+24,len(reps)))
        pop[ids]=masks(ctx,k,m,parts,params,ids).sum(1)
    print('Computed exact entry volumes for',len(pop),'source types.',flush=True)
    total=6*m*m*parts
    lo=lam*SQRT3LO*d*d/(2*total)
    hi=lam*SQRT3HI*d*d/(2*total)

    members={int(t):occupancy(int(t)*lo)[0] for t in np.unique(pop)}
    q3=np.array([members[int(t)] for t in pop],dtype=np.int64)
    assert int(pop.min()) > 0
    assert int(q3.max()) * retain.denominator >= retain.numerator * UNIT
    q3=q3[orbit]
    q=np.array([np.roll(q3,(j-3)*k*k) for j in (2,3,4)])
    # Finite error controls for the exact probability that t fixed cells are empty.
    big=10**20
    base_lo=(big*exp_bounds(hi)[0]).__floor__()
    base_hi=(big*exp_bounds(lo)[1]).__ceil__()
    el=eh=big
    table=np.empty(total+1,dtype=np.int64)
    for t in range(total+1):
        v=el*MASS//big
        assert (eh*MASS+big-1)//big-v <= 2
        table[t]=v
        el=el*base_lo//big
        eh=(eh*base_hi+big-1)//big
    all_masks=[u for u in upsets(3) if 0<u<255]
    assert len(all_masks)==18
    bits=np.array([[(u>>i)&1 for i in range(8)] for u in all_masks],dtype=np.int64)
    a,b=retain.as_integer_ratio()
    assert 0<a<b<=200 and b**3*MASS*10<2**63
    weights=np.array([a**i.bit_count()*(b-a)**(3-i.bit_count()) for i in range(8)])
    cards=bits@weights
    # Each coarse parent shape sees exactly m^2/k^2 identical-area atoms
    # in each coarse source triangle before the incoming disk is imposed.
    best=np.full((len(reps),len(cards)),-MASS*64,dtype=np.int64)
    equal=(m//k)**2*parts
    for bins in binsets:
        if isinstance(bins,int):bins=[bins]*3
        assert len(bins)==3
        labels,lev,shape=axes(q,bins)
        sz=int(np.prod(shape))
        larger=total-equal*prefix(np.bincount(labels,minlength=sz),shape)
        outside=table[larger]
        required=np.flatnonzero(best.min(1)<=0)
        print('grid',shape,'parents left',len(required),flush=True)
        for parent in required:
            parent_mask=masks(ctx,k,m,parts,params,[parent])[0]
            # Every count and intermediate sum is a nonnegative integer below
            # 2^53, so the binary64 weighted bincount sums them exactly.
            assert total < 2**53
            counts=np.bincount(labels,weights=parent_mask,minlength=sz).astype(np.int64)
            inner=prefix(counts,shape)
            cdf=outside-table[larger+inner]
            val=atoms(cdf,lev)
            # Three contractions round down by <1 each, with initial CDF
            # error <=2. Each atom uses <=8 moments, for error <=40.
            score=b**3*(bits@(val-40))-cards*(int(cdf.flat[-1])+2)
            comp=b**3*(-(1-bits)@(val+40))+(b**3-cards)*(int(cdf.flat[-1])-2)
            best[parent]=np.maximum(best[parent],np.maximum(score,comp))
        if int(best.min())>0:break
    loc=np.unravel_index(np.argmin(best),best.shape)
    result=Q(int(best[loc]),b**3*MASS)
    print('intensity, spacing, mesh, extremal parent, weakest event:',lam,d,(k,m),loc[0],hex(all_masks[loc[1]]))
    print('lowest signed joint excess:',result,float(result),flush=True)
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The verification requires enabled assertions.")
    lam = Q(2097, 1000)
    spacing = Q(137, 200)
    params = [859, 1124, 19, 106, 63, 4113, 160]
    grids = [40, [42, 140, 42], [54, 200, 54], [70, 500, 70]]
    margin = verify_upper(60, 300, spacing, lam, grids, params)
    assert margin == Q(453, 12500000000) and margin > 0
    lower = Q(3849, 5000)
    assert lower >= 0 and 27 * lower**2 < 16
    assert Q('2.097') == lam and Q('0.7698') == lower
    print(json.dumps({'interval': ['0.7698', '2.097']}))
