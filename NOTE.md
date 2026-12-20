# A possible refinement of the bounds in Larsen's "Bertrand's Postulate for Carmichael Numbers"

Reference: D. Larsen, *Bertrand's Postulate for Carmichael Numbers*, IMRN 2023,
arXiv:2111.06963v2. Section and page numbers below refer to the arXiv version.

This note follows Larsen's argument closely and changes only the choice of parameters; the
construction and all of the analytic input are his. It has not been peer reviewed, and comments
and corrections are welcome.

Notation: $L_2(x)=\log\log x$ and $L_3(x)=\log\log\log x$.

---

## 1. Larsen's theorem

**Theorem 1 (Larsen).** For every $\delta\gt 0$ and every $x\ge x_0(\delta)$ there are at least

```math
\exp\!\Big(\frac{\log x}{(\log\log x)^{2+\delta}}\Big)
```

Carmichael numbers in $\big[x,\ x+\dfrac{x}{(\log x)^{1/(2+\delta)}}\big]$.

## 2. The proposed refinement

Let $E,\gamma$ be the Alford–Granville–Pomerance/Erdős constants of §3 (a proportion $\gamma$ of the
primes $p\le x$ have $P^+(p-1)\le x^{1-E}$), with $\eta=\gamma/2$. Let $C\gt 0$ be the constant of
Theorem 2 (Bombieri–Vinogradov with one exceptional modulus), and put $K=\max(1,64/C^2)$.

**Theorem 1\* (proposed).** Fix $\kappa$ with $1-E\lt \kappa\lt 1$ and put $c=\eta^2/(48K)$. Then for all
sufficiently large $x$ there are at least

```math
\exp\!\Big(\frac{c\,\log x}{(\log\log x\cdot\log\log\log x)^{2}}\Big)
```

Carmichael numbers in

```math
\Big[x,\;x+\frac{x\,\exp\big((\log\log x)^{\kappa}\big)}{\sqrt{\log x}}\Big].
```

If correct, this is stronger than Theorem 1 for every $\delta\gt 0$, in both respects:

* **Interval.** The new length is $x/(\log x)^{1/2-\varepsilon(x)}$ with
  $\varepsilon(x)=(\log\log x)^{\kappa-1}\to0$. Larsen's is $x/(\log x)^{1/2-\delta/(4+2\delta)}$ for a
  fixed $\delta$. The ratio of the two lengths tends to $0$.
* **Count.** The exponent would go from $\log x/L_2^{2+\delta}$ to $c\log x/(L_2L_3)^2$. The ratio
  of the exponents, $c L_2^{\delta}/L_3^{2}$, tends to $\infty$.

Both statements, and "Theorem 1\* ⟹ Theorem 1 for every $\delta\gt 0$", are proved in Lean
(`interval_ratio_tendsto_zero`, `count_ratio_tendsto_top`, `larsen_theorem1_of_improved`).
Baker–Harman's value $1-E=0.2961$ makes any $\kappa\gt 0.2961$ admissible, for example $\kappa=0.3$.

## 3. Where the parameters leave room

At scale $y$ the construction uses about $e^{u}$ prime pairs, where $u=u(y)=\eta y/(2\log y)$. Each prime
has size about $\Upsilon$. It outputs, for every $z\in[Z_-(y),Z_+(y)]$, at least $e^{e^{u}/3}$
Carmichael numbers in $[z,\ z e^{1/A}]$. Since $\log z\asymp e^{u}\log\Upsilon$:

* **Count.** The count is $\approx\exp(c\log z/\log\Upsilon)$. Larsen takes
  $\log\Upsilon=y^{2+2\Delta}$ with $\Delta=\delta/24$. Condition 3 of his Theorem 3 forces this:
  $\log x\ge(\log d_+)^{2+\epsilon}$, where $\log d_+\approx4y$. The result is the denominator
  $(\log\log z)^{2+\delta}$.
* **Interval.** The interval is $\approx z/A$ with $A=e^{\eta y/((4+6\Delta)\log y)}$, against
  $\sqrt{\log z}\approx e^{\eta y/(4\log y)}\cdot y^{O(1)}$. The $\Delta$'s in
  $V=e^{\eta y/((4+2\Delta)\log y)}$, $W=e^{\eta y/((4+4\Delta)\log y)}$ and $A$ each cost a factor
  $(\log z)^{O(\Delta)}$.

Neither loss seems to be necessary. Theorem 2 has a full $e^{C\sqrt{\log x}}$ saving, so the
moduli should only need $\log d_+\ll\sqrt{\log x}$, and the non-clustering parameters should only
need polylogarithmic slack, plus a factor $\lambda(L)$.

## 4. The modifications

### 4.1 Theorem 3′: a weaker modulus condition

> **Theorem 3′.** Theorem 3 holds with condition 3 replaced by
> **3′:** $\log d_+\le\frac C2\sqrt{\log x}$, and with $x$ sufficiently large in terms of $m$ alone
> (no $\epsilon$).

*Proof sketch.* As far as we can see, condition 3 is used only once, in the display on p. 7:
$\frac{2d_+x}{e^{C\sqrt{\log(2d_+x)}}}\le\frac{2x}{e^{C\sqrt{\log x}-(\log x)^{1/(2+\epsilon)}}}$.
Under 3′ the same quantity is at most $2x e^{-\frac C2\sqrt{\log x}}$ (Lean: `error_term_le`), and
this is $\ll x/(\log x)^{100N^2+1}$ (`error_term_small`). For large $x$, condition 3′ also gives
$d_+\le x^{1/9}$ (so $dx^{1/3}\le(2d_+x)^{2/5}$) and $\log(dx)\sim\log x$; the latter is used in the
lower bound for $\Pi(x)$. Finally, Larsen's condition 3 implies 3′ once $x$ is large
(`paper_condition_implies_new`), so Theorem 3′ contains Theorem 3. $\square$

With $\log d_+=2\log L^{\ast}\le4y$, condition 3′ holds for $x=\Upsilon=\lceil e^{Ky^2}\rceil$ as soon as
$K\ge64/C^2$ (`upsilon_admissible`).

### 4.2 New parameters

Put $\bar\lambda=\exp\big(2y^{1-E}/(1-E)\big)$. This is Larsen's bound (5) for $\lambda(L)$. Take

| | Larsen | here |
|---|---|---|
| $\Upsilon$ | $\lceil e^{y^{2+2\Delta}}\rceil$ | $\lceil e^{Ky^2}\rceil$ |
| $V$ | $e^{\eta y/((4+2\Delta)\log y)}$ | $e^{u/2}/(8\sqrt{y}\bar\lambda)$ |
| $W$ | $e^{\eta y/((4+4\Delta)\log y)}$ | $V/(2Ky^2)^{M+5}$ |
| $A$ | $e^{\eta y/((4+6\Delta)\log y)}$ | $W/(8y\bar\lambda)$ |

Everything else is unchanged ($M$, $\mathbf P$, $L$, $Y=\Upsilon L$, $N_\pm$, and $Z_\pm$ with the new
$\Upsilon$). Note that $\log A=u/2-R(y)$ with $R(y)=O(\log y+y^{1-E})$.

### 4.3 Checking the constraints of §3–§4

Write $T=\log\Upsilon\in[Ky^2,Ky^2+1]$ and $\tau=8\sqrt{\log\Phi/N}$. The table lists the threshold
in Theorem 4 and the place each constraint is used. Each entry is a Lean theorem, proved for all
large $y$. The list itself was compiled from the paper by hand and may be incomplete; it is the
step of this note that most needs checking.

| # | constraint | used in | Lean |
|---|---|---|---|
| 3′ | $\log d_+\le4y\le\frac C2\sqrt{\log\Upsilon}$ | Theorem 3′ applied with $x=\Upsilon$, $d_+=(L^{\ast})^2$ (p. 10) | `upsilon_admissible` |
| C7 | $VW\le Y/y$ | Lemma 4 needs $VW\ll n=Y$ | `eventually_VW_le` |
| C4 | $W/V=(2Ky^2)^{-(M+5)}\le(\log Y)^{-(M+5)}$, so Lemma 4 gives $\lvert U_j\rvert\le\binom M2 O\big(8Y/(\log Y)^{M+1}\big)=o\big(Y/(\log Y)^M\big)$ | size of $U_j$ (p. 13) | `W_div_V`, `lemma4_bound`, `eventually_log_2WlogY_le` |
| C8 | $e^{u}\cdot4(M+1)(2Ky^2)^M\le e^{2\log2\cdot u}$, so $\lvert\mathbf Q\rvert\gt e^{u}$ | pigeonhole (p. 14) | `eventually_pigeonhole` |
| C9 | $Q_{N_+}\gt Z_+^2$, $Q_{N_-}\lt Z_-^2$, and steps $\lt 2\log Y$ | choice of $n$ (p. 23) | `eventually_sizes` |
| — | $Z_-(y+1)\le Z_+(y)$ | covering all large $z$ (p. 26) | `eventually_overlap` |
| C10 | $N\gt (\log q_0)^5$, $N\gt (\lambda(L)\log\varphi(L))^5$, $\lvert B\rvert\le\sqrt N\log q_0/36$ | hypotheses of Theorem 4 (Lemma 5) | `eventually_theorem4_hyps` |
| C6 | $\log\Phi\le5y$ | Lemma 5 | `eventually_logΦ_le` |
| C1 | $4\tau\lambda(L)\le1$ | case $k=0$ of hypothesis (4) | `eventually_threshold` |
| C2 | $\tau\lambda(L)/2\pi\le1/V$ | case $k\ne0$ of (4): rescaling | `eventually_threshold` |
| C3 | $4A\lambda(L)\log\Phi/2\pi\le W$ | case $k\ne0$ of (4): rescaling | `window_scale` |
| C5 | $A\ge e$ | $A\gt 1$ in Theorem 4, and $e^{1/A}\le1+2/A$ | `eventually_one_le_logA` |
| C11 | $2^{N-C'(\sqrt{N_+}+\log\Phi)}\ge e^{e^{u}/3}$ | final count (p. 25) | `eventually_final_count` |

**Hypothesis (4) of Theorem 4.** This is a slight reorganization of Lemma 5. Fix $\omega$ with
$\frac{2}{\lambda(L)\log q_0}\lt |\omega|\lt 4A\log\Phi$ and $\alpha$ with $|\alpha|\ge2\pi/\lambda(L)$. Suppose a
prime $q$ satisfies $|\omega\log q-k\alpha|\lt \tau$.

* **$k=0$ is impossible.** $|\omega\log q|\ge1/\lambda(L)$ because $q^2\ge q_0$, and
  $\tau\le1/(4\lambda(L))$ by C1.
* **$k\ne0$.** Put $\omega'=\omega/\alpha$. Then $|\omega'|\lt 4A\lambda(L)\log\Phi/2\pi\le W$ by C3, and
  $|\omega'\log q-k|\lt \tau\lambda(L)/2\pi\le1/V$ by C2. Since $k_0\notin U_j$, at most one prime of
  each pair satisfies this for the given $\omega'$.

So at most half of the primes satisfy (4).

### 4.4 Eliminating $y$

Let $z\in[Z_-(y),Z_+(y)]$, so $\log z\in[e^{u}T/3,\ 11e^{u}T/12]$ and
$u\le L_2(z)\le u+\log(Ky^2+1)$.

* **Count.** $u\ge\sqrt y$ for large $y$, so $L_3(z)\ge\log u\ge\frac12\log y$. Hence
  $L_2L_3\ge u\cdot\frac12\log y=\eta y/4$. Also $\log z\le e^{u}Ky^2$, so
  $c\log z/(L_2L_3)^2\le e^{u}/3$ with $c=\eta^2/(48K)$.
* **Interval.** $e^{1/A}\le1+2/A$. Then
  $\log(2/A)+\tfrac12L_2(z)\le\log2+R(y)+\tfrac12\log(Ky^2+1)\le u^\kappa\le L_2(z)^\kappa$.
  The middle inequality holds for large $y$ precisely because $\kappa\gt 1-E$, so that
  $y^{1-E}=o\big((y/\log y)^\kappa\big)$. Hence $2/A\le e^{L_2(z)^\kappa}/\sqrt{\log z}$.
* **Covering.** $Z_-(y+1)\le Z_+(y)$ for all large integers $y$. So every large $x$ lies in some
  window, and Theorem 1\* follows (Lean: `window_bounds`, `improved_theorem`). $\blacksquare$

## 5. Remarks on the limits of the method (heuristic, not proved here)

* The exponent $2$ on $\log\log x$ seems to come from the $e^{-C\sqrt{\log x}}$ saving of Theorem 2,
  which is limited by possible Siegel zeros. That saving forces
  $\log\Upsilon\gg(\log L)^2\asymp(L_2L_3)^2$. Under GRH, where the error term has a power saving,
  the same argument should allow $\log\Upsilon\asymp y$ and so give $\exp\big(c\log x/(L_2L_3)\big)$.
* The exponent $1/2$ in the interval seems to come from the threshold $\sqrt{\log\Phi/N}$ of
  Theorem 4, which forces $V\lesssim\sqrt N\approx(\log z)^{1/2}$. Going beyond $1/2$ would seem to
  need a different Theorem 4.

## 6. What the Lean development proves, and what it assumes

**Proved in Lean** (`#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`):

| file | contents |
|---|---|
| `CarmichaelBounds/Korselt.lean` | Korselt's criterion (sufficiency), and Larsen's product construction: primes $dk_0+1$ with $d\mid L$, $\gcd(k_0,L)=1$ and product $\equiv1\pmod L$ give a Carmichael number (`larsen_product_isCarmichael`) |
| `CarmichaelBounds/ErrorTerm.lean` | Theorem 3′ bookkeeping: `error_term_le`, `error_term_small`, `paper_condition_implies_new`, `upsilon_admissible` |
| `CarmichaelBounds/Asymptotics.lean` | `key_asymp`: $C_0+C_1\log y+C_2y^{1-E}\le(\eta y/2\log y)^\rho$ eventually, for $\rho\gt 1-E$ |
| `CarmichaelBounds/Parameters.lean` | the new $V,W,A,\Upsilon$ and constraints C1–C11 |
| `CarmichaelBounds/MainTheorem.lean` | eliminating $y$, covering, `improved_theorem`, comparison with Theorem 1 and strictness |

**Assumed, as an explicit hypothesis rather than an `axiom`.** The analytic engine of the paper is
taken as given: Maynard's theorem through Theorem 3′, Theorem 2, the Lemma 4 count, and the Fourier
Theorem 4. Its output for the new parameters is the predicate `ConstructionOutput`:

> for all large integers $y$ and all $z\in[Z_-(y),Z_+(y)]$ there are at least $e^{e^{u(y)}/3}$
> Carmichael numbers in $[z,\ z e^{1/A(y)}]$.

This is the last display of §4, with the parameters of 4.2. C1–C11 and Theorem 3′ check the
requirements on the parameters listed in 4.3; that the engine then produces `ConstructionOutput`
is Larsen's argument and is not formalized. The main formal statement is:

```lean
theorem improved_theorem (P : Params) (T : ℕ → ℝ)
    (hT : ∀ y : ℕ, P.K * (y : ℝ) ^ 2 ≤ T y ∧ T y ≤ P.K * (y : ℝ) ^ 2 + 1)
    (hC : ConstructionOutput P T) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (P.c * Real.log x / (L₂ x * L₃ x) ^ 2) ≤
        (carmichaelCount x (x + x * Real.exp (L₂ x ^ P.κ) / Real.sqrt (Real.log x)) : ℝ)
```

## 7. Tests

```
python tests/test_lean_verification.py
```

The suite has seven tests:

1. `lake build` succeeds, with no errors and no `sorry`.
2. The source files contain no `sorry`, `admit`, `axiom` or `native_decide`.
3. The axiom audit passes for all 29 main theorems.
4. Concrete numbers are kernel-checked. 561, 2821 ($k_0=3$, $L=20$) and 8911 ($k_0=2$, $L=99$) come
   from Larsen's construction. 1105, 1729, 2465, 6601 and 41041 come from Korselt. 15, 341 (a base-2
   pseudoprime) and 7 are proved not to be Carmichael numbers.
5. False claims are rejected: "15 is Carmichael", a wrong modulus $L$ in the construction, and the
   comparison theorem with $\kappa=1$.
6. The audit catches a planted `sorry`.
7. The audit catches a planted `axiom`.
