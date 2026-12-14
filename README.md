# Attainment of the Exact John-Nirenberg Constant in BMO^p for All p >= 1

This repository contains the manuscript and five-layer verification suite for:

**Attainment of the Exact John-Nirenberg Constant in BMO^p for All p >= 1 and the Structural Obstruction to A_infinity Bellman Duality**
by Lluis Eriksson (2026).

## Summary of Results

1. **Resolution of the Slavin-Vasyunin Conjecture (Theorem 1.1).** We prove that for every p >= 1 (resolving the open conjecture of Slavin and Vasyunin, *St. Petersburg Math. J.* 28, 2017 / arXiv:1601.03848, for all p > 2), the exact John-Nirenberg constant epsilon_0(p) of BMO^p((0,1)) is attained in the weak-type John-Nirenberg inequality via a unified, Bellman-free argument.
2. **Explicit Integral John-Nirenberg Bounds (Corollary 1.3).** We establish explicit sharp-pole bounds for the integral John-Nirenberg constant C(epsilon, p) for all p >= 1 and epsilon in [0, epsilon_0(p)), together with sharp residue bounds as epsilon approaches epsilon_0(p).
3. **Exact Subfactorial Identities and Large-p Asymptotics (Proposition 1.4).** We prove epsilon_0(2m)^(2m) = !(2m), epsilon_0(2m+1)^(2m+1) = 2(2m+1)!/e - !(2m+1), B_1 = 1 - e^(-1), B_2 = 1 (matching the optimal global constant K(2) = e of Vasyunin and Volberg), and lim_{p -> infty} B_p/p = lim_{p -> infty} B_p(0)/p = 1 - e^(-1).
4. **Exact Structural Obstruction to A_infinity Bellman Duality (Theorem 1.5).** We derive the exact leading asymptotic defect between Slavin and Vasyunin's lower Bellman function b_{p,C}(0,C) and (epsilon_0(p) xi)^p as C -> infty, showing strictly b_{p,C}(0,C)^(1/p) < epsilon_0(p) xi^+(C) for all large C and every p > 2, and evaluating the exact lambda^((p-2)/(p+1)) e^(-epsilon_0(p) lambda) asymptotic envelope M_p(lambda) of the single-interval A_infinity duality method.

## Repository Layout

- `paper/main.tex` and `paper/main.pdf`: Complete LaTeX manuscript and compiled PDF.
- `verify/verify_zero_float.py`: Zero-float exact rational interval certification (AST `(0, 0, 0)`, pure `fractions.Fraction`).
- `verify/hp_check.py`: 65-digit `mpmath` cross-verification of constants, kernel monotonicity, asymptotic defect ratio, and rational enclosure bracketing.
- `tests/test_verify.py`: Pytest suite (`pytest -W error`) including five adversarial negative controls.
- `lean/BmoPAttainment.lean` and `lean/AuditAxioms.lean`: Constructive `Init`-only Lean 4.36.0 formalization (`-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, axioms strictly within `{propext, Quot.sound}`).

## Reproducing All Verification Layers

```bash
# Layer (a): Zero-float exact rational interval certification
python verify/verify_zero_float.py

# Layer (b): 65-digit mpmath precision cross-check
python verify/hp_check.py

# Layer (c): Pytest suite with adversarial negative controls
pytest -W error -v tests/test_verify.py

# Layer (d): Constructive Init-only Lean 4.36.0 build and axiom audit
cd lean && lake build BmoPAttainment && lake env lean AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).
