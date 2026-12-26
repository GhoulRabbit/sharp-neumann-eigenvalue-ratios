"""Exact coefficient checks for the field, flow, matching and stability arguments.

No dependencies are needed for the exact polynomial identities.  For
the optional numerical tests use Python with mpmath.
"""
from collections import defaultdict
from fractions import Fraction as Rat
from itertools import chain
import sys


class Polynomial:
    """Sparse polynomial over the rationals, indexed by sorted monomials."""
    def __init__(self, data):
        if isinstance(data, str):
            data = {(data,): 1}
        elif isinstance(data, (int, Rat)):
            data = {(): data}
        self.terms = {k: Rat(v) for k, v in data.items() if v}

    def __neg__(self):
        return Polynomial({k: -v for k, v in self.terms.items()})

    def __add__(self, other):
        other = as_poly(other)
        out = defaultdict(Rat, self.terms)
        for k, v in other.terms.items():
            out[k] += v
        return Polynomial(out)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        other = as_poly(other)
        out = defaultdict(Rat)
        for k, v in self.terms.items():
            for m, a in other.terms.items():
                out[tuple(sorted(chain(k, m)))] += v*a
        return Polynomial(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        result = Polynomial(1)
        for _ in range(n):
            result *= self
        return result

    def __truediv__(self, n):
        return self * Rat(1, n)

    def derivative(self, name):
        out = {}
        for k, v in self.terms.items():
            if name in k:
                rest = list(k)
                rest.remove(name)
                out[tuple(rest)] = v*k.count(name)
        return Polynomial(out)


def as_poly(x):
    return x if isinstance(x, Polynomial) else Polynomial(x)


def variables(names):
    return map(Polynomial, names.split())


def verify(label, residual):
    assert not residual.terms, (label, residual.terms)
    print("zero polynomial:", label)


def exact():
    v, z, H, t, alpha, pi, w = variables("v z H t alpha pi w")
    # w is phi_z.  The following partial derivatives use the PDE to
    # replace z*phi_v and the angle derivative dt/dphi = 1+t^2.
    L = 1+t*t
    A = (L*alpha+t)/2
    B = 1+t*alpha
    verify("A_phi", A.derivative("t")*L+A.derivative("alpha")-L*B)
    verify("B_phi", B.derivative("t")*L+B.derivative("alpha")-2*A)
    verify("A and B", L*B-2*t*A-1)
    F = (A-t*B)*z+v*B/2
    G = -z*B/2
    P = 1-(v-2*z*t)*w

    def angle(q):
        return q.derivative("t")*L+q.derivative("alpha")

    def z_dv(q):
        return z*q.derivative("v")+angle(q)*P

    def dz(q):
        return q.derivative("z")+angle(q)*w

    div = z*z_dv(F)-v*F-z*G+H*(z*dz(F)+z_dv(G))+dz(G)*H**2
    expected = z**2-B*((H+t*z)**2+(v-t*z)**2)/2-z*A*w*(H-v+2*t*z)**2
    verify("completed divergence before the last square estimate", div-expected)
    verify("final square estimate",
           2*((H+t*z)**2+(v-t*z)**2)-(H+v)**2-(H-v+2*t*z)**2)

    # Symbols with suffix r are evaluated at -t and pi-alpha.
    Ar = (L*(pi-alpha)-t)/2
    Br = 1-t*(pi-alpha)
    verify("flux normalization", 2*Br*A+2*B*Ar-pi)
    verify("slope of the affine bound", 2*Br-2*B+2*t*pi)
    verify("touching value after clearing denominators",
           2*(Br-B)*(L*alpha+t)+2*pi*L*B-2*pi)
    beta, tm, tp, Hn = variables("beta tm tp Hn")
    Bm, Bp = beta*B, beta*Br
    verify("cancellation of value and normal derivative",
           Br*(v*Bm-z*Bm*Hn)+B*(-v*Bp+z*Bp*Hn))

    # The characteristic coordinates s, c are sin, cos of vartheta-tau.
    m, b, tau, s, c = variables("m b tau s c")
    V = (m-b*tau)*s+b*c
    Z = (m-b*tau)*c

    def dtau(q):
        return q.derivative("tau")-c*q.derivative("s")+s*q.derivative("c")

    verify("characteristic for v", dtau(V)+Z)
    verify("characteristic for Z", c*dtau(Z)+c*V-2*Z*s)


    # Version 2. The phase estimate uses c = cot(t), b = B/(1-B).
    v, p, c, s, b = variables("v p c s b")
    dv = p+b*(p-c*v)
    dp = -s*s*v+b*c*(p-c*v)
    verify("phase equation",
           s*(dv*p-v*dp)-s*(p*p+s*s*v*v)-s*b*(p-c*v)**2)
    verify("integration by parts on a nodal interval",
           (1+b)*(dv*p+v*dp-dv*dv+s*s*v*v)+b*(dv-c*v)**2)
    x = Polynomial("x")
    # x = cos(t), so the numerator of H^2 is s^2*(1-x^2).
    verify("reference phase derivative",
           s*(x*x+s*s*(1-x*x))-s-s*(s*s-1)*(1-x*x))
    prev, cur = Polynomial(1), x
    for k in range(1, 33):
        d = cur.derivative("x")
        residual = (1-x*x)*d.derivative("x")-x*d+k*k*cur
        assert not residual.terms, (k, residual.terms)
        prev, cur = cur, 2*x*cur-prev
    print("zero polynomial: Chebyshev eigenvalue equation, degrees 1 to 32")
    # Weighted exponential interval: after removing the common factor
    # the two errors are (a-1)*cos(t)-b*sin(t), (1-a)*cos(t)-b*sin(t).
    # Replace b^2 by 1-a^2 and sin^2(t) by 1-x^2 in their sum of squares.
    a = Polynomial("a")
    A = 2*((a-1)**2*x*x+(1-a*a)*(1-x*x))
    avg = Polynomial(0)
    for key, value in A.terms.items():
        assert key.count("x") in [0, 2]
        avg += Polynomial({tuple(z for z in key if z != "x"):
                           value/(2 if "x" in key else 1)})
    verify("two squared errors on an exponential interval",
           2*avg-4*(1-a))


if __name__ == "__main__" and not __debug__:
    raise RuntimeError("Please run Python with assertions enabled.")


def numerics():
    import mpmath as mp
    mp.mp.dps = 45
    pi = mp.pi

    def Y(alpha):
        return (alpha-mp.cos(alpha)*mp.sin(alpha))/pi

    def profile(y):
        lo, hi = mp.mpf(0), pi
        for _ in range(125):
            mid = (hi+lo)/2
            if Y(mid) > y:
                hi = mid
            else:
                lo = mid
        return 2*mp.sin((hi+lo)/2)**2/pi

    print("Level comparison for the height on S^2 of radius sqrt(2)")
    print("x = cosine of colatitude, u = sqrt(3)*x, probability area")
    print("x      energy below       q             Phi          q/Phi")
    for i in [0, 10, 20, 30, 40, 45, 49]:
        x = mp.mpf(i)/50
        y = (2+3*x-x**3)/4
        q = 3*(1-x*x)**mp.mpf("1.5")/(4*mp.sqrt(2))
        P = profile(y)
        assert q < P
        print("%.2f   %.10f   %.10f   %.10f   %.10f" % (x, y, q, P, q/P))
    print("Weighted intervals with metric length pi/a, density exp(2*b*s)")
    print("a        b          q/Phi       7th positive eigenvalue")
    for a in [mp.mpf(1)/5, mp.mpf(3)/5, mp.mpf(4)/5, mp.mpf(1)]:
        b = mp.sqrt(1-a*a)
        def u(x):
            return -mp.sqrt(2*a**3/pi)*mp.exp(-b*x)*(
                mp.cos(a*x)+(b/a)*mp.sin(a*x))
        def grad_energy(x):
            return mp.exp(2*b*x)*mp.diff(u, x)**2
        for j in range(1, 7):
            x = (pi/a)*j/7
            y = mp.quad(grad_energy, [0, x])
            ratio = grad_energy(x)/profile(y)
            assert abs(ratio-a) < mp.mpf("1e-31")
            assert abs(mp.diff(u, x, 2)+2*b*mp.diff(u, x)+u(x)) < mp.mpf("1e-35")
        print("%.3f   %.7f   %.7f   %.7f" % (a, b, ratio, b*b+49*a*a))

    print("Mixed interval modes, integral of h^2 and the comparison form")
    for k in [2, 3, 6, 10]:
        coeff = [mp.mpf((-1)**j)/j for j in range(1, k+1)]
        def H(x):
            # Finite sum valid also at the endpoints.
            return sum(a * sum(mp.cos((j-1-2*i)*x) for i in range(j))
                       for j, a in enumerate(coeff, 1))
        def deriv(x):
            return -sum(a * sum((j-1-2*i)*mp.sin((j-1-2*i)*x) for i in range(j))
                        for j, a in enumerate(coeff, 1))
        def integral(f):
            return 2*mp.quad(lambda x: mp.sin(x)**2*f(x)**2, [0, pi])/pi
        mass = integral(H)
        form = mass+integral(deriv)
        assert abs(mass-sum(a*a for a in coeff)) < mp.mpf("1e-32")
        assert abs(form-k) < mp.mpf("1e-32")
        print("%2d    %.10f     %.10f" % (k, mass, form))


if __name__ == "__main__":
    if sys.argv[1:] == ["--numerics"]:
        numerics()
    elif not sys.argv[1:]:
        exact()
    else:
        raise SystemExit("usage: python checks.py [--numerics]")
