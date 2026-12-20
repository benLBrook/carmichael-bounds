# Carmichael numbers in short intervals: notes on Larsen's construction

This repository contains a short note on D. Larsen's paper *Bertrand's Postulate for Carmichael
Numbers* (IMRN 2023, [arXiv:2111.06963](https://arxiv.org/abs/2111.06963)), together with Lean 4 /
Mathlib code that checks part of it.

Everything here builds directly on Larsen's construction and analytic arguments. The note asks how
far his choice of parameters can be pushed, and suggests that a different choice may give somewhat
stronger bounds. It has not been peer reviewed, and comments and corrections are very welcome.

## Summary

Larsen proved that for every fixed $\delta \gt 0$ and all sufficiently large $x$ there are at least
$\exp\big(\log x/(\log\log x)^{2+\delta}\big)$ Carmichael numbers in
$\big[x,\ x + x/(\log x)^{1/(2+\delta)}\big]$. The note argues that his method, with the parameters
chosen differently, should also give the following.

**Theorem 1\* (proposed).** Fix $\kappa$ with $1 - E \lt \kappa \lt 1$. There is a constant $c \gt 0$
such that for all sufficiently large $x$ there are at least

```math
\exp\Big(\frac{c\log x}{(\log\log x\cdot\log\log\log x)^{2}}\Big)
```

Carmichael numbers in

```math
\Big[x,\ x + \frac{x\exp\big((\log\log x)^{\kappa}\big)}{\sqrt{\log x}}\Big].
```

Here $E$ is the exponent in the Alford–Granville–Pomerance estimate for shifted primes: a positive
proportion of the primes $p \le x$ have every prime factor of $p - 1$ at most $x^{1-E}$. Baker and
Harman's version of that estimate allows any $\kappa \gt 0.2961$. The constant is
$c = \eta^2/(48K)$, with $\eta$ and $K$ defined in [NOTE.md](NOTE.md).

| | Theorem 1 (Larsen) | Theorem 1\* (proposed) |
|---|---|---|
| interval length | $x/(\log x)^{1/2-\delta/(4+2\delta)}$ | $x/(\log x)^{1/2-\varepsilon(x)}$, where $\varepsilon(x) = (\log\log x)^{\kappa-1} \to 0$ |
| number of Carmichael numbers | $\exp\big(\log x/(\log\log x)^{2+\delta}\big)$ | $\exp\big(c\log x/(\log\log x\cdot\log\log\log x)^{2}\big)$ |

Theorem 1\* would imply Theorem 1 for every $\delta \gt 0$ (this implication is checked in Lean), with
a modest gain in both respects: the exponent of $\log x$ in the interval length tends to $1/2$, and
the exponent $2+\delta$ in the count becomes $2$, at the cost of a factor $(\log\log\log x)^2$. Both
statements are asymptotic; no explicit $x_0$ is computed.

The gain comes from one observation about Larsen's Theorem 3. Its condition
$\log x \ge (\log d_+)^{2+\epsilon}$ seems to be used only to bound a single error term, and there
the weaker condition 3′, $\log d_+ \le (C/2)\sqrt{\log x}$, appears to suffice. That would allow
primes of size about $e^{Ky^2}$ instead of $e^{y^{2+2\Delta}}$, after which the parameters $V$, $W$
and $A$ can be chosen with less slack. [NOTE.md](NOTE.md) goes through the changes
section by section and is meant to be read alongside the paper.

## What the Lean code checks

The Lean code checks the bookkeeping; it is not a formalization of Larsen's theorem. It builds with
no `sorry`, and `#print axioms` lists only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) for each of its 29 main theorems.

**Proved in Lean**

- Korselt's criterion (sufficiency), and the arithmetic step of Larsen's construction: a product of
  distinct primes $dk_0 + 1$ with $d \mid L$, $\gcd(k_0, L) = 1$ and product $\equiv 1 \pmod L$ is a
  Carmichael number (`larsen_product_isCarmichael`).
- The error-term estimate behind condition 3′: it gives the bound that Larsen's proof needs, it
  follows from his condition, and it holds for the new prime size (`error_term_le`,
  `error_term_small`, `paper_condition_implies_new`, `upsilon_admissible`).
- The inequalities C1–C11 that the argument needs from the new parameters (`Parameters.lean`).
- The final deduction: the output of the construction gives Theorem 1\* (`improved_theorem`),
  Theorem 1\* implies Theorem 1 (`larsen_theorem1_of_improved`), and the comparison in the table
  holds (`interval_ratio_tendsto_zero`, `count_ratio_tendsto_top`).

**Not formalized.** The analytic heart of the paper is taken as given: the use of Maynard's sieve,
the Bombieri–Vinogradov-type Theorem 2, Lemma 4 and the Fourier-analytic Theorem 4. Its conclusion
for the new parameters enters the Lean code as an explicit hypothesis, `ConstructionOutput`:

> for all large integers $y$ and all $z \in [Z_-(y), Z_+(y)]$ there are at least $e^{e^{u(y)}/3}$
> Carmichael numbers in $[z,\ z e^{1/A(y)}]$.

The list C1–C11 was compiled from the paper by hand. Whether Larsen's argument really delivers
`ConstructionOutput` for the new parameters is the part that most needs a careful check by someone
who knows the paper well.

The main formal statement is:

```lean
theorem improved_theorem (P : Params) (T : ℕ → ℝ)
    (hT : ∀ y : ℕ, P.K * (y : ℝ) ^ 2 ≤ T y ∧ T y ≤ P.K * (y : ℝ) ^ 2 + 1)
    (hC : ConstructionOutput P T) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (P.c * Real.log x / (L₂ x * L₃ x) ^ 2) ≤
        (carmichaelCount x (x + x * Real.exp (L₂ x ^ P.κ) / Real.sqrt (Real.log x)) : ℝ)
```

## Repository layout

| Path | Contents |
|---|---|
| `CarmichaelBounds/Korselt.lean` | Korselt's criterion and Larsen's product construction |
| `CarmichaelBounds/Asymptotics.lean` | elementary asymptotic estimates |
| `CarmichaelBounds/ErrorTerm.lean` | condition 3′ and the error-term estimate |
| `CarmichaelBounds/Parameters.lean` | the new parameters and the inequalities C1–C11 |
| `CarmichaelBounds/MainTheorem.lean` | Theorem 1\* and the comparison with Theorem 1 |
| `tests/test_lean_verification.py` | test suite |
| `tests/lean/` | Lean files used by the tests: examples, axiom audit, negative tests |
| `NOTE.md` | the note itself |

## Building

You need [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The Lean
and Mathlib versions (`v4.37.0-rc1`) are pinned in `lean-toolchain` and `lakefile.toml`, and elan
installs the matching Lean automatically.

```sh
lake exe cache get   # download prebuilt Mathlib (a few GB) instead of compiling it
lake build
```

## Tests

```sh
python tests/test_lean_verification.py -v
```

The suite needs Python 3.9 or later and takes a few minutes. Its seven tests check that:

1. `lake build` succeeds with no errors and no `sorry`;
2. the library sources contain no `sorry`, `admit`, `axiom`, `native_decide` or `implemented_by`;
3. all 29 main theorems depend only on the standard axioms;
4. concrete cases are kernel-checked: 561, 2821 and 8911 are Carmichael numbers by Larsen's
   construction, and 1105, 1729, 2465, 6601 and 41041 by Korselt's criterion, while 15, 341
   (a base-2 pseudoprime) and 7 are proved not to be;
5. Lean rejects false statements: "15 is a Carmichael number", the construction with a wrong
   modulus, and the comparison theorem with $\kappa = 1$;
6. the audit detects a planted `sorry`;
7. the audit detects a planted `axiom`.

GitHub Actions runs the build and the tests on every push and pull request
(`.github/workflows/ci.yml`).

## Acknowledgements

The note, the Lean code and the tests were prepared with substantial help from Claude, an AI
assistant made by Anthropic. The construction and all of the analytic input are Larsen's; any
errors in adapting them are mine.

## References

- D. Larsen, *Bertrand's Postulate for Carmichael Numbers*, Int. Math. Res. Not. IMRN 2023.
  [arXiv:2111.06963](https://arxiv.org/abs/2111.06963).
- W. R. Alford, A. Granville and C. Pomerance, *There are infinitely many Carmichael numbers*,
  Ann. of Math. (2) 139 (1994), 703–722.
- R. C. Baker and G. Harman, *Shifted primes without large prime factors*, Acta Arith. 83 (1998),
  331–361.

## License

Apache License 2.0. See [LICENSE](LICENSE).
