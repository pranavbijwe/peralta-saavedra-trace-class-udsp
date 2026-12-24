# Complete Resolution of Problem 10.11: UDSP and the Exact Optimal Modulus for the Trace-Class $C\_1(H)$ (Complex and Real, Finite and Infinite Dimensional)

**Status:** `COMPLETE_CLOSURE` — both questions of Problem 10.11 (`prob:C1-udsp`) are settled for every non-zero real or complex Hilbert space $H$ (finite-dimensional, separable or non-separable infinite-dimensional).

**Source:** Antonio M. Peralta and Pedro Saavedra, *"Double spheres, measures of eccentricity, partial isometries and tripotents"*, [`arXiv:2612.39683v1`](https://arxiv.org/abs/2612.39683v1) (Dec 23, 2026), Section 10, Problem 10.11 (`prob:C1-udsp`), and Proposition `prop:ell1-udsp`.

---

## The Problem

Let $H$ be a non-zero Hilbert space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ and let $C\_1(H)$ be the trace class with trace norm $\Vert a\Vert\_1 = \mathrm{tr}|a|$. A point $v \in \mathrm{Sph}\_{C\_1(H)}(e)$ lies in the double sphere $\mathrm{Sph}^2\_{C\_1(H)}(e)$ when $\Vert v\Vert\_1 = 1$ and $\Vert v - e\Vert\_1 = 2$. Problem 10.11 (`prob:C1-udsp`) asks:

1. Does $C\_1(H)$ have the uniform double sphere property (UDSP)?
2. If so, can the modulus $\delta(\varepsilon)$ in Proposition `prop:ell1-udsp` (namely $\delta(\varepsilon) = 2 - \sqrt{4 - \varepsilon^2}$ in the complex case and $\delta(\varepsilon) = \varepsilon$ in the real case) be used independently of $\dim H$?

---

## Main Theorem

**Theorem (Complete Solution of Problem 10.11).** Let $H \neq \{0\}$ be a Hilbert space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$.

### Part A — Existence with a Sharp Dimension-Independent Bound

$C\_1(H)$ has the UDSP. More precisely, for every $e \in \mathrm{ext}(B\_{C\_1(H)})$, every $a \in B\_{C\_1(H)}$, and every $0 < \varepsilon \le 2$ with $\Vert a - e\Vert\_1 \ge \varepsilon$, there exists $v \in \mathrm{Sph}^2\_{C\_1(H)}(e)$ satisfying

```math
\|a - v\|_1^2 + \|a - e\|_1^2 \le 2\bigl(1 + \|a\|_1^2\bigr) \le 4,
```

and consequently

```math
\|a - v\|_1 \le \sqrt{4 - \varepsilon^2} = 2 - \delta(\varepsilon), \qquad \delta(\varepsilon) := 2 - \sqrt{4 - \varepsilon^2}.
```

### Part B — Sharp Modulus and the Real-vs-Complex Dichotomy

- **Complex case ($\mathbb{K} = \mathbb{C}$, any $\dim\_{\mathbb{C}} H \ge 1$).** The exact optimal UDSP modulus of $C\_1(H)$ is $\delta(\varepsilon) = 2 - \sqrt{4 - \varepsilon^2}$. Hence the complex $\ell\_1$-modulus of Proposition `prop:ell1-udsp` holds independently of $\dim H$.
- **Real case ($\mathbb{K} = \mathbb{R}$).**
  - If $\dim\_{\mathbb{R}} H = 1$, then $C\_1(\mathbb{R}) \cong \mathbb{R}$ has exact modulus $\delta(\varepsilon) = \varepsilon$.
  - If $\dim\_{\mathbb{R}} H \ge 2$, then for **every** $0 < \varepsilon < 2$ the real $\ell\_1$-modulus $\delta(\varepsilon) = \varepsilon$ of Proposition `prop:ell1-udsp` **fails** on $C\_1(H)$, and the exact optimal UDSP modulus of $C\_1(H)$ is again $\delta(\varepsilon) = 2 - \sqrt{4 - \varepsilon^2}$.

**Why the real $\ell\_1$-modulus fails.** Pick orthonormal $e\_1, e\_2$, let $\theta \in (0, \pi]$ with $\varepsilon = 2\sin(\theta/2)$, and set $E = e\_1 e\_1^\ast$ and $a = (\cos\theta\, e\_1 + \sin\theta\, e\_2)e\_1^\ast$. Then $\Vert a - E\Vert\_1 = \varepsilon$, while every $v \in \mathrm{Sph}^2\_{C\_1(H)}(E)$ obeys

```math
\|a - v\|_1 \ge \sqrt{4 - \varepsilon^2} > 2 - \varepsilon \qquad (0 < \varepsilon < 2).
```

The lower bound is certified by an explicit contraction $Q$ of norm $\le 1$ with $\mathrm{Re}\,\mathrm{tr}(Q(a - v)) = 2\cos(\theta/2) = \sqrt{4 - \varepsilon^2}$ (see Section 3 of [`PROOF.md`](PROOF.md)).

---

## Proof Architecture

1. **Exterior-square trace-norm lemma $(\star\star)$.** Decompose $H = \mathbb{K} e\_1 \oplus e\_1^\perp$ and write $B$ in block form

```math
B = \begin{pmatrix} \beta & r \\ c & D \end{pmatrix}, \qquad \beta = e_1^* B e_1, \quad D = (I - E) B (I - E)|_{e_1^\perp}.
```

The exterior square satisfies
   $\Vert Y\Vert\_1^2 = \Vert Y\Vert\_2^2 + 2\Vert\Lambda^2 Y\Vert\_1$ and $\Vert B - E\Vert\_2^2 = \Vert B\Vert\_2^2 + 1 - 2\mathrm{Re}\,\beta$. Moreover $\Lambda^2(B - E) = \Lambda^2 B - S$, where $S$ is unitarily equivalent to $D \oplus 0$; hence
   $\Vert B - E\Vert\_1^2 \le \Vert B\Vert\_1^2 + 1 - 2\mathrm{Re}\,\beta + 2\Vert D\Vert\_1$.
2. **General unitary bound $(\dagger)$ and unitary approximation.** For a unitary $U = E \oplus U\_2$ fixing $e\_1$ and $v\_U = -U^\ast P$, Hilbert–Schmidt Cauchy–Schwarz and $(\star\star)$ applied to $U a$ combine into
   $\Vert a - v\_U\Vert\_1^2 + \varepsilon\_0^2 \le 2(\rho^2 + 1) + 2(\Vert U\_2 M\Vert\_1 + \mathrm{Re}\,\mathrm{tr}(U\_2 M))$.
   The isometry $W\_\infty = E \oplus (-\widetilde T)$ gives $v\_\infty \in \mathrm{Sph}^2(E)$:
   - If $(\mathrm{ran}\,\widetilde T)^\perp = \{0\}$, take $U = W\_\infty^\ast$; the correction term cancels identically and $\Vert a - v\_\infty\Vert\_1^2 + \varepsilon\_0^2 \le 2(\rho^2 + 1) \le 4$.
   - Otherwise $\dim e\_1^\perp = \aleph\_0$; explicit unitaries $U^{(N)}$ satisfy $v^{(N)} \to v\_\infty$ in trace norm by Dominated Convergence and the tail term is bounded by $2\sum\_{n>N} s\_n \to 0$.
   The polar factor $V$ of $a = \rho V P$ is never extended to a unitary.
3. **Sharpness and real-case reversal.** Hahn–Banach turns every $v \in \mathrm{Sph}^2(E)$ into a contraction $Z$ with $Z e\_1 = e\_1$ and $-v = Z^\ast P$; the explicit contraction $Q = \cos(\theta/2)Z + \sin(\theta/2)(e\_1 e\_2^\ast - (Z e\_2)e\_1^\ast)$ then gives $\mathrm{Re}\,\mathrm{tr}(Q(a - v)) = 2\cos(\theta/2) = \sqrt{4 - \varepsilon^2}$.

The complete self-contained proof is in [`PROOF.md`](PROOF.md).

---

## Verification Summary

| Artifact | What it verifies | Result |
| :--- | :--- | :--- |
| [`PROOF.md`](PROOF.md) | Complete proof of Parts A and B for all finite/infinite-dimensional real and complex Hilbert spaces, edited to GFM math hygiene (zero operator-name macros macros, fenced math blocks, live `gh api /markdown` clean). | Complete |
| [`lean/PeraltaTraceClassUDSP.lean`](lean/PeraltaTraceClassUDSP.lean) | Standalone zero-Mathlib **Lean 4.37.1**: exterior-square block identity for all finite $n$; list square-splitting identity; Gaussian integer and rational $\lvert\beta - 1\rvert^2$ identity; 2D Cauchy–Schwarz; $(\dagger)$ closing and Case-1 bound; `2 x 2` trace-duality core; exact $Q$ orthogonality and $Q$-duality identity; sharp real optimality in rational and integer Pythagorean form. | **PASS**, 17 theorems, `0` warnings, `0` sorry, `0` custom axioms, compiles in `< 1 s` |
| [`verify/verify_peralta_10_11.py`](verify/verify_peralta_10_11.py) | SymPy exact wedge block identity ($d = 3, 4$) and exact real optimality witness $Q$; SVD verification of $(\star\star)$ and the main bound across 408 matrices / 1208 normalized cases ($d = 2..5$, real and complex, random, rank-1, nilpotent, zero, $\rho \in \{0, 0.3, 0.7, 1.0\}$); dual witness $Q$ on $d = 2, 3, 4$; infinite-dimensional weighted unilateral shift ($D = 60$); 9 Red-Beam planted-error controls including the real $\ell\_1$-modulus failure and the $\ell\_2$ infinite-dimensional lemma obstruction. | **PASS**, 5/5 positive controls, 9/9 planted errors detected, `~0.3 s` |
| [`verify/audit_lean.py`](verify/audit_lean.py) | Mechanical audit: exhaustive `#print axioms` on every public theorem, forbidden-token scan, `autoImplicit false` check, anti-vacuity inhabitation check. | **PASS**, 0 warnings |
| [`verify/replay.sh`](verify/replay.sh) | One-command replay of the Python verifier and the Lean audit. | exit `0` |

**Quick start:**

```bash
bash verify/replay.sh
```

Requirements: `lean` 4.37.1 (zero Mathlib), `python3` with `numpy` and `sympy` for the numerical verifier.

---

## Formal vs. Paper-and-Pencil Scope

The Lean 4 file formally verifies every **finite-dimensional and algebraic pillar**: the exterior-square block identity, the singular-value square-splitting identity, the Gaussian modulus expansion, the Cauchy–Schwarz core, the $(\dagger)$ closing algebra, the trace-duality identity ensuring $-W P \in \mathrm{Sph}^2(E)$, the exact $2 \times 2$ optimality witness $Q$, and the strict real inequality $(2c)^2 > (2 - 2s)^2$. The infinite-dimensional functional-analysis ingredients — existence of the polar partial isometry $T$ with $\dim\ker M \le \dim\ker M^\ast$, the SVD/Polar decomposition of trace-class operators, strong convergence of the unitary approximants $U^{(N)}$, and Dominated Convergence in $C\_1(H)$ — are carried out in full in [`PROOF.md`](PROOF.md) and independently audited; they are not formalized in the standalone Lean file (that would require Mathlib's Hilbert-space and trace-class infrastructure).

---

## Authorship, License, and AI Disclosure

**Sole human author:** Pranav Bijwe. **License:** MIT (see [`LICENSE`](LICENSE)), Copyright (c) 2026 Pranav Bijwe.

**AI collaborators (full disclosure):**

- **Gemini 4 Neon** — orchestration; the 5-line exterior-square $\Lambda^2 H$ proof idea; the isolated 5-Gate Blind Skeptical Referee verification; the infinite-dimensional unitary approximation repair; and the real-case dual optimality witness $Q$.
- **DeepSeek** — the initial reduction and trace-norm inequality discovery, the Lean 4 formalization, and the verification packaging.

All mathematical claims were independently re-verified from scratch (SymPy, high-precision SVD, infinite-dimensional shift truncation, Lean 4.37.1 audit, and 9 planted-error controls) before release.
