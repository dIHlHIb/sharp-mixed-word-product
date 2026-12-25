"""Integer audit of Algorithm 11. No hardware floating-point operations needed."""
from itertools import product
from random import Random
from math import isqrt
from time import sleep
import sys


def rn(n, p):
    """Round n on its current dyadic grid. Includes carry into a new binade."""
    shift = abs(n).bit_length() - p
    if shift <= 0:
        return n
    unit = 1 << shift
    q, r = divmod(n, unit)    # floor also for negative n
    return (q + (2*r > unit or (2*r == unit and q % 2))) * unit


def separate(h, t, p):
    return (abs(t) << p) < (1 << abs(h).bit_length()) if h else t == 0


def valid(p, words):
    x, l, y, m, n = words
    return (all(rn(a, p) == a for a in words) and rn(x+l, p) == x
            and separate(y, m, p) and separate(m, n, p))


def multiply(p, words, literal=True, trace=None):
    """Input integers in one common unit, output in the square of that unit."""
    x, l, y, m, n = words
    def R(a):
        return rn(a, p)

    def S(a, b):
        h = R(a+b)
        if literal:
            ap = R(h-b)
            bp = R(h-ap)
            e = R(R(a-ap) + R(b-bp))
            assert h+e == a+b
        else:
            e = a+b-h
        return h, e

    def M(a, b):
        h = R(a*b)
        e = R(a*b-h)
        assert a*b == h+e
        return h, e

    H, L = M(x, y)
    A, a = M(x, m)
    B, b = M(l, y)
    w, d = S(A, B)
    v, t = S(L, w)
    C = R(l*m + d)
    D = R(x*n + b)
    Z = R(D + a)
    j, e4 = S(C, Z)
    k, e3 = S(t, j)
    i, e2 = S(v, k)
    e0, e1 = S(H, i)
    mask = 0
    tail = []
    carry = e1
    for z in (e2, e3):
        h, f = S(carry, z)
        mask = 2*mask + bool(f)
        if f:
            tail.append(h)
            carry = f
        else:
            carry = h
    tail.extend(S(carry, e4))
    out = (e0, *tail[:2])
    losses = (l*n, l*m+d-C, x*n+b-D, D+a-Z, sum(tail[2:]))
    assert (x+l)*(y+m+n) == sum(out)+sum(losses)
    if trace is not None:
        trace.extend((H,L,A,a,B,b,v,t,d,C,D,Z,e0,e1,e2,e3,e4,e0))
        trace.extend(tail + [0]*(4-len(tail)))
    return out, losses, mask


def ratio(p, words, literal=True):
    assert valid(p, words), (p, words)
    x, l, y, m, n = words
    out, loss, mask = multiply(p, words, literal)
    assert separate(out[0], out[1], p) and separate(out[1], out[2], p), (words, out)
    den = abs((x+l)*(y+m+n))
    num = abs(sum(loss)) << (3*p)
    if not den:
        assert out == (0, 0, 0)
        return 0, 1, mask
    margin = 10*den-num
    if p >= 6 and (margin <= 0 or (margin**2 << p) <= den**2):
        raise ArithmeticError((p, words, out, loss))
    return num, den, mask


def decimal(a, b, digits=14):
    q, r = divmod(a, b)
    return f"{q}.{10**digits*r//b:0{digits}d}"


def run(label, p, cases, literal=True):
    hits = [0]*4
    best, base, where = -1, 1, None
    for index, words in enumerate(cases):
        if index and index%1000 == 0 and "--pause" in sys.argv:
            sleep(0.45)
        a, b, k = ratio(p, words, literal)
        hits[k] += 1
        if a*base > best*b:
            best, base, where = a, b, words
    print(label, p, sum(hits), hits, decimal(best, base),
          where if "--show" in sys.argv else "", flush=True)
    return best, base


def published():
    # Equation (3), in units of u^3.
    q, t = 2**53, 2**27
    return ((q+3*t)*q*q, (q-t)*q, (q+3*t//2+6)*q*q,
            (2*q-5*t)*q, 2*q-26)


def extension(p):
    """Two parities obtained directly from the 2019 binary64 data."""
    assert p >= 16
    q, t = 1 << p, 1 << ((p+1)//2)
    h = t*t//q
    words = ((q+3*t)*q*q, (q-t)*q, (q+3*t//h+6)*q*q,
             (2*q-(3*h-1)*t)*q, 2*q-26)
    assert p != 53 or words == published()
    out, loss, _ = multiply(p, words)
    expect = ((q-t)*(2*q-26)*q, 2*q**3, (2*q-78*t)*q*q, 4*q**3, 0)
    assert loss == expect, (p, loss, expect)
    a, b, _ = ratio(p, words)
    assert (10*b-a)*q < 151*t*b
    return words


def heads(p):
    # Every normalized positive high word and all combinations of endpoint
    # tails, zeros and signs. For negative x tail at x=1, include u/2.
    q = 1 << p
    for h in range(q, 2*q, 2):
        for g in range(q, 2*q, 2):
            for l, m, n in product((-q if h > q else -q//2, 0, q),
                                   (-1, 0, 1), (-1, 0, 1)):
                words = (h*q*q, l*q, g*q*q, m*(2*q-2)*q, n*(2*q-2))
                if valid(p, words):
                    yield words


def random_words(p, count, seed):
    rng = Random(seed)
    q = 1 << p
    s = 1 << (9*p)
    def head():
        return rng.choice((-1, 1))*rng.randrange(q, 2*q, 2)*(s//q)
    def tail(a, dw=False):
        if not a or not rng.randrange(12):
            return 0
        half = 1 << (abs(a).bit_length()-p-1)
        if dw and not rng.randrange(8):
            return rng.choice((-half, half))
        gap = rng.choice((0, 0, 1, rng.randrange(2*p+1))) + dw
        return rng.choice((-1, 1))*rng.randrange(q, 2*q, 2)*(half >> (p+gap))
    for _ in range(count):
        x, y = head(), head()
        l = tail(x, True)
        while rn(x+l, p) != x:
            l = tail(x, True)
        m = tail(y)
        yield x, l, y, m, tail(m)


def directed(p, count):
    # Perturb the public binary64 example, targeting small products near 1
    # and midpoint transitions in all three rounded expressions.
    rng = Random(420+p)
    q = 1 << p
    def nearby(center, upper, even=True):
        step = rng.choice((1, 2, 4, max(1, s//64)))
        j = min(upper, max(0, center + rng.randint(-10, 10)*step))
        return j-j%2 if even else j
    h = 1 if p%2 == 0 else 2
    for trial in range(count):
        s = (1 << ((p+1)//2)) if trial%2 else max(2, isqrt(2*q)//2*2)
        i = nearby(3*s, q-2)
        j = nearby(3*s//(h if trial%2 else 2)+6, q-2)
        l = max(1, nearby(s, q//2, False))
        m = nearby(((3*h-1) if trial%2 else 5)*s, q)
        n = nearby(26, q)
        signs = (1,1,1) if trial%3 else tuple(rng.choice((-1,1)) for _ in range(3))
        if not i and signs[0] < 0:
            l = q//2  # half-width interval just below 1
        yield ((q+i)*q*q, signs[0]*(q-l)*q, (q+j)*q*q,
               signs[1]*(2*q-max(2,m))*q, signs[2]*(2*q-max(2,n)))


def special():
    for p in (6, 7, 16, 53, 113):
        q = 1 << p
        x = q**3
        step = q*q
        endpoint = (2*q-2)*q
        assert rn(x-step//2,p) == x and rn(x-step//2-1,p) < x
        assert rn(x+step,p) == x and rn(x+3*step,p) == x+4*step
        assert rn(-x-3*step,p) == -x-4*step
        assert not valid(p,(x,0,x,0,1))
        assert not valid(p,(x,0,x,2*step,0))
        assert not valid(p,(x,0,x,endpoint,2*q))
        assert not valid(p,(x+2*step,step,x,0,0))
        for words in ((0,0,x,endpoint,2*q-2), (x,-step//2,0,0,0),
                      (x,step,x,-endpoint,2*q-2), (x,0,x,0,0)):
            ratio(p,words)
    # Re-evaluate the p=6 grid maximum with both operands in units of 2^-18.
    a,b,k = ratio(6,(4352*64,49*64,270336,-7808,-120))
    assert a*1154857608 == b*8956936192 and k == 2
    # A pair of early emissions can lose more than G u^3 (here G = 2).
    w = (88*4096,41*64,92*4096,122*64,-88)
    out,loss,mask = multiply(6,w)
    assert mask == 3 and abs(loss[-1])*8 == 9*2**19
    ratio(6,w)
    # Binary64 winner of the directed sample, first replayed on the u^3 grid.
    q = 2**53
    w = ((q+402653188)*q*q, (q-134217720)*q, (q+222298118)*q*q,
         (2*q-671088656)*q, 2*q-2)
    a,b,_ = ratio(53,w)
    assert 99999988*b < 10**7*a < 99999989*b


def main(full=False):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    special()
    print("test p count branch-counts maximum(truncated)")
    a, b = run("eq3", 53, [published()])
    assert 9999997*b < 10**6*a < 9999999*b
    for p in list(range(16, 401))+[512, 1023, 2048]:
        words = extension(p)
        if p in (16,17,24,53,64,113):
            run("family", p, [words])
    for p in (6, 7, 8, 11, 16, 24, 32, 53, 80, 113):
        run("random", p, random_words(p, 10000 if full else 150, 3300+p))
        run("directed", p, directed(p, 5000 if full else 150))
    for p in ((6,7,8) if full else (6,)):
        run("boundary", p, heads(p))
    print("All checks passed.")


if __name__ == "__main__":
    main("--full" in sys.argv)
