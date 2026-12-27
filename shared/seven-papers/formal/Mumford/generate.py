"""Reconstruct exact rational witness data for the Lean certificates.

Run with Python 3 and SymPy from any directory. Only HalfData.lean in this
directory is written. The upstream script is loaded without running its main.
"""
import ast
from pathlib import Path
import runpy

import sympy as sp

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "Inputs" / "pairings.py"


def main():
    table = {}
    for node in ast.walk(ast.parse(SOURCE.read_text(encoding="utf-8"))):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "half":
            index = ast.literal_eval(node.args[0])
            if index in table:
                raise ValueError(f"duplicate octic for A={index}")
            table[index] = ast.literal_eval(node.args[3])
    assert set(table) == {19, 1027}

    src = runpy.run_path(str(SOURCE))
    x, m = src["x"], src["m"]
    out = [
        "-- Generated from pairings.py by generate.py. The data are checked in Half.lean and Scalars.lean.",
        "import Mumford.Certificate",
        "",
        "namespace Seven.Mumford",
        "",
    ]

    def qpoly(name, expression):
        poly = sp.Poly(expression, m, domain=sp.QQ)
        coefficients = [str(poly.nth(i)) for i in range(max(0, int(poly.degree()) + 1))] if not poly.is_zero else []
        out.append(f"def {name} : QPoly := [")
        if coefficients:
            out.extend("  " + c + ("," if i + 1 < len(coefficients) else "")
                       for i, c in enumerate(coefficients))
        out.append("]")
        out.append("")

    for a, input_index, output_index, v_div, params in (
        (19, 1, 2, 13, (-79, -247, sp.Rational(255, 32), sp.Rational(3, 32))),
        (1027, 2, 4, 1, (sp.Rational(1, 13), sp.Rational(79, 19), sp.Rational(32, 3), 0)),
    ):
        modulus, red, n, w, h = src["half"](a, src[f"U{input_index}"], src[f"V{input_index}"], table[a])
        qpoly(f"octic{a}", modulus)
        qpoly(f"n{a}", n)
        qpoly(f"wLinear{a}", sp.Poly(w, x).nth(1))
        qpoly(f"wConstant{a}", sp.Poly(w, x).nth(0))
        other_u, other_v = src[f"U{output_index}"], src[f"V{output_index}"] / v_div
        a_char, b_char, z0, z1 = params
        norm = src["norm"]
        w0, h0 = w.subs(x, 0), h.subs(x, 0)
        t = red(norm(w, other_u) / w0**2)
        den = red(a_char * h0**2 * t)
        h1, h2 = red(norm(other_u, h)), norm(other_u, other_v)
        k0 = red((b_char*h2+a_char*h1)/den)
        k1 = red(-(norm(other_u, h+other_v)-h1-h2)/den)
        c = src["scalar"](red, w, h, other_u, other_v, *params)
        for name, value in (
            ("t", t), ("kZero", k0), ("kOne", k1), ("scalarC", c),
            ("invWSq", red(1 / w0**2)), ("invDen", red(1 / den)), ("invT", red(1/t)),
        ):
            qpoly(f"{name}{a}", value)
        if a == 19:
            qpoly("scalarL", red(norm(src["U3"], h+src["V3"])))

    out.extend(("end Seven.Mumford", ""))
    import argparse
    cli = argparse.ArgumentParser()
    cli.add_argument("--check", action="store_true")
    dest = HERE / "HalfData.lean"
    text = "\n".join(out)
    if cli.parse_args().check:
        if dest.read_text(encoding="utf-8") != text:
            raise ValueError("Mumford data mismatch")
        print("Mumford witness data matches")
    else:
        dest.write_bytes(text.encode("utf-8"))


if __name__ == "__main__":
    main()
