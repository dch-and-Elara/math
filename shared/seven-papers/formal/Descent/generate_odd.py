"""Export residue factors, principal generators and local odd-prime square tests."""
from functools import lru_cache
from math import prod
import sys

sys.dont_write_bytecode = True

import sympy as sp
from sympy.polys.domains import ZZ
from sympy.polys.galoistools import gf_factor

from generate import Z, export, read_archive

FIELDS = {
    "J": Z**4 - 2*Z**3 - 3*Z**2 + 4*Z + 1,
    "B": Z**4 - 2*Z**3 + 7*Z**2 - 6*Z - 3,
}
THETA = {"J": 16*Z**3-36*Z**2-40*Z+73, "B": 4*Z**3-4*Z**2+24*Z+9}


def rational_poly(expr):
    return sp.Poly(expr, Z, domain=sp.QQ)


@lru_cache(maxsize=None)
def read(text):
    return rational_poly(sp.sympify(text.replace("^", "**"), locals={"z": Z}))


def coeffs(poly):
    return list(reversed(poly.all_coeffs())) if not poly.is_zero else []


def lean_list(entries):
    return "[" + ", ".join(str(entry) for entry in entries) + "]"


def power_mod(base, exponent, factor):
    result = sp.Poly(1, Z, modulus=factor.get_modulus())
    while exponent:
        if exponent % 2:
            result = (result*base).rem(factor)
        base = (base*base).rem(factor)
        exponent //= 2
    return result


def residue(poly, factor):
    # Lean uses the product of the coefficient denominators, even for witnesses
    # whose original expression has degree greater than three.
    den = prod(int(c.q) for c in poly.all_coeffs())
    p = int(factor.get_modulus())
    assert den % p != 0
    return sp.Poly.from_list([int(c*den**2) for c in poly.all_coeffs()], Z, modulus=p).rem(factor)


def nonsquare(factor, order):
    p = int(factor.get_modulus())
    for i in range(1, p):
        t = sp.Poly(i if factor.degree() == 1 else Z+i, Z, modulus=p)
        if power_mod(t, order//2, factor).nth(0) == -1:
            return t
    raise ValueError(f"No nonsquare found for {factor}")


def square_root(a, factor, order, nonres):
    # Tonelli-Shanks in the finite residue field.
    d, s = order - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    c = power_mod(nonres, d, factor)
    t = power_mod(a, d, factor)
    root = power_mod(a, (d+1)//2, factor)
    while not t.is_one:
        i, y = 0, t
        while not y.is_one and i < s:
            y = (y*y).rem(factor)
            i += 1
        assert 0 < i < s
        b = power_mod(c, 2**(s-i-1), factor)
        c = (b*b).rem(factor)
        root = (root*b).rem(factor)
        t = (t*c).rem(factor)
        s = i
    assert (root*root).rem(factor) == a
    return root


class Factor:
    def __init__(self, side, p, q, multiplicity, columns):
        self.field = rational_poly(FIELDS[side])
        self.q = q
        self.order = p**q.degree()
        self.nonres = nonsquare(q, self.order)
        self.multiplicity = multiplicity
        self.pi, = [read(x) for x in columns if residue(read(x), q).is_zero]
        self.inverse = sp.invert(self.pi, self.field)

    def lean(self):
        p, k = int(self.q.get_modulus()), self.q.degree()
        if k == 1:
            a = b = []
        else:
            x = sp.Poly(Z, Z, modulus=p)
            a, b, g = sp.gcdex(self.q, power_mod(x, p**(k//2), self.q) - x)
            assert g.is_one
            a, b = coeffs(a), coeffs(b)
        q = rational_poly(self.q.as_expr())
        over_prime = self.inverse.mul_ground(p)
        over_factor = (q*self.inverse).rem(self.field)
        assert all(int(c.q) % p for h in (over_prime, over_factor) for c in h.all_coeffs())
        return (f"⟨{coeffs(q)}, {k}, {self.multiplicity}, {a}, {b}, "
                f"{coeffs(self.pi)}, {coeffs(over_prime)}, {coeffs(over_factor)}, "
                f"{coeffs(self.nonres)}⟩")

    @lru_cache(maxsize=None)
    def value(self, g):
        u = g
        for e in range(32):
            r = residue(u, self.q)
            if not r.is_zero:
                break
            u = (u*self.inverse).rem(self.field)
        else:
            raise ValueError(f"Unable to normalize {g}")
        bit = not power_mod(r, self.order//2, self.q).is_one
        if bit:
            r = (r*sp.invert(self.nonres, self.q)).rem(self.q)
        root = square_root(r, self.q, self.order, self.nonres)
        division = f"some ({e}, {coeffs(u)})" if e else "none"
        return f"⟨{division}, {str(bit).lower()}, {coeffs(root)}⟩", e%2 + 2*bit


def factors(side, p, columns):
    f = sp.Poly(FIELDS[side], Z)
    _, qs = gf_factor(list(map(int, f.all_coeffs())), p, ZZ)
    return [Factor(side, p, sp.Poly.from_list(q, Z, modulus=p), e, columns) for q, e in qs]


def representative(side, twist, row, pair):
    x, y = pair
    z = x - THETA[side]
    if y == 0:
        return rational_poly(twist*z)
    assert row["quadratic"].startswith("w^2-")
    a = int(row["quadratic"].removeprefix("w^2-"))
    return rational_poly(z**2-a*y*y)


def row_values(side, twist, entry, row, fs):
    def values(g):
        result = [factor.value(g) for factor in fs]
        return lean_list(x for x, _ in result), sum(v*4**i for i, (_, v) in enumerate(result))

    ws = [values(representative(side, twist, row, xy)) for xy in row["abscissas"]]
    gs = [values(read(x)) for x in entry["columns"]]
    ls = [values(read(x)) for x in entry["named"]]
    span = [0]
    for _, bit in ws + gs:
        if bit not in span:
            span += [bit ^ z for z in span]
    assert [span.index(bit) >> len(ws) for _, bit in gs] == row["quotient"]
    assert [span.index(bit) for _, bit in ls] == row["named"]
    return ",\n  ".join(lean_list(c for c, _ in section) for section in (ws, gs, ls))


def main():
    data, _ = read_archive()
    pairs = {}
    checks = []
    for side in ("J", "B"):
        for i, (d, entry) in enumerate(data[side]["runs"].items()):
            name = f"{side}{i}"
            for j, row in enumerate(entry["local"]):
                p = row["place"]
                if p < 3:
                    continue
                key = (side, p)
                if key not in pairs:
                    pairs[key] = factors(side, p, entry["columns"])
                values = row_values(side, int(d), entry, row, pairs[key])
                checks.append((name, j, f"{side}p{p}", values))

    lines = [
        "-- Generated by generate_odd.py from the quartic equations and descent.json.",
        "import Descent.Odd",
        "",
        "namespace Seven.Descent.OddArchive",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 2500000",
        "",
    ]
    for (side, p), fs in pairs.items():
        name = f"{side}p{p}"
        lines += [f"def {name} : OddPlace := ⟨.{side}, {p}, ["]
        lines += [f"  {f.lean()}," for f in fs]
        lines += ["]⟩", f"theorem {name}_checked : {name}.check = true := by decide +kernel", ""]
    lines += [
        "structure CheckedRow where",
        "  place : OddPlace",
        "  run : Run",
        "  index : Fin run.localRows.length",
        "  certificate : OddRow",
        "  factors_checked : place.check = true",
        "  projection_checked : certificate.projectCheck place run run.localRows[index] = true",
        "",
    ]
    for name, j, spec, values in checks:
        lines += [
            f"def {name}_{j}_data : OddRow := ⟨",
            f"  {values}⟩",
            f"def {name}_{j} : CheckedRow :=",
            f"  ⟨{spec}, Archive.{name}, ⟨{j}, by decide +kernel⟩, {name}_{j}_data,",
            f"    {spec}_checked, by decide +kernel⟩",
            "",
        ]
    lines += [
        "def rows : List CheckedRow := [" + ", ".join(f"{n}_{j}" for n, j, _, _ in checks) + "]",
        f"theorem row_count : rows.length = {len(checks)} := rfl",
        "",
        "theorem CheckedRow.sound (c : CheckedRow) :",
        "    c.place.prime = c.run.localRows[c.index].place ∧",
        "    c.place.factors.length = c.run.localRows[c.index].dimension ∧",
        "    ∃ ws gs ls, c.certificate.masks c.place c.run c.run.localRows[c.index] = some (ws, gs, ls) ∧",
        "      Projected c.run.localRows[c.index] ws gs ls :=",
        "  OddRow.projectCheck_sound c.projection_checked",
        "",
        "end Seven.Descent.OddArchive",
        "",
    ]
    export("OddArchive.lean", lines)


if __name__ == "__main__":
    main()
