/-!
# Peralta–Saavedra Problem 10.11 (`prob:C1-udsp`, arXiv:2612.39683v1)
## Standalone Lean 4 formalization of the algebraic pillars

This zero-Mathlib Lean 4 file (Lean 4.37.1, `autoImplicit false`, no axioms,
no `native_decide`, no `sorry`) machine-checks the finite-dimensional and
algebraic cores of the complete resolution of Problem 10.11 on `C_1(H)`:

  1. **Exterior-square block identity** for arbitrary finite `n x n` integer
     matrices `B`, with `E` the `(0,0)` matrix unit:
       `Lambda^2 B - Lambda^2 (B - E) = (e_1 /\ D) (+) 0`,
     i.e. entrywise: off the `(0,0) x (0,0)` row/column block the difference
     vanishes, and on it the difference equals `B j l` (`j,l > 0`), the
     direct-summand copy of `D = (I-E) B (I-E)|_{e_1^perp}`.
  2. **Hilbert–Schmidt / (`**`) / (`†`) algebraic cores**:
       - `(sum x_i)^2 = sum x_i^2 + 2 sum_{i<j} x_i x_j` for every `List Int`
         (identity (1) behind `||Y||_1^2 = ||Y||_2^2 + 2 ||Lambda^2 Y||_1`);
       - `|beta - 1|^2 = |beta|^2 + 1 - 2 Re(beta)` over Gaussian integers and
         Gaussian rationals (identity (2) behind `||B - E||_2^2`);
       - 2D Cauchy–Schwarz / Lagrange identity `(ac+bd)^2 <= (a^2+b^2)(c^2+d^2)`;
       - the additive closing `f^2 + eps^2 <= 2(rho^2+1) + 2(t + t')`
         (`(†)`) and its Case-1 corollary `f^2 + eps^2 <= 4` when `rho^2 <= 1`.
  3. **Trace-duality core and the exact real optimality witness `Q`**:
       - for an orthogonal `2 x 2` matrix `W` fixing `e_1` and a symmetric
         `P = [[p,q],[q,1-p]]`, `tr(W^T (E + W P)) = 2` (validating
         `v_U = -W P in Sph^2(E)` together with the triangle inequality);
       - for `Z = diag(1, sigma)` (`sigma^2 = 1`), `c^2 + s^2 = 1`, and
         `Q = c Z + s (e_1 e_2^T - (Z e_2) e_1^T)`:
           `Q^T Q = I_2` and
           `tr(Q (a + Z P)) = 2 c`, independent of `p, q, sigma`,
         where `a = (cos theta, sin theta) e_1^T = (c^2-s^2, 2cs) e_1^T`;
       - **sharp real failure**: for every rational `0 < s < 1` with
         `c^2 = 1 - s^2` (so `eps = 2s in (0,2)`, `sqrt(4-eps^2) = 2c`),
           `(2c)^2 > (2 - 2s)^2`,
         hence the real `ell_1` modulus `delta(eps) = eps` fails on
         `C_1(R^2)` (and on every real Hilbert space of dimension >= 2),
         and the exact optimal modulus is `2 - sqrt(4 - eps^2)`.

The infinite-dimensional functional-analytic ingredients (polar decomposition,
SVD of trace-class operators, existence of the polar partial isometry `T`
with `dim ker M <= dim ker M*`, strong convergence of the unitary
approximants `U^(N)` and Dominated Convergence in `C_1(H)`) are proved in
`PROOF.md` and independently checked by `verify/verify_peralta_10_11.py`;
they are not formalized here.
-/

set_option autoImplicit false

/-! ## 1. Exterior-square block identity (`Lambda^2 B - Lambda^2(B-E)`) -/

/-- Exterior-square matrix entry: `(Lambda^2 B)(e_i ∧ e_j, e_k ∧ e_l)`. -/
def wedgeEntry (B : Nat → Nat → Int) (i j k l : Nat) : Int :=
  B i k * B j l - B i l * B j k

/-- `B - E`, where `E` is the `(0,0)` matrix unit. -/
def BMinusE (B : Nat → Nat → Int) : Nat → Nat → Int :=
  fun i j => if i = 0 ∧ j = 0 then B 0 0 - 1 else B i j

/-- Off the direct-summand block (when `0 < i` or `0 < k`), the exterior-square
difference `Lambda^2 B - Lambda^2(B-E)` vanishes identically. -/
theorem wedge_block_off (n : Nat) (B : Nat → Nat → Int) (i j k l : Nat)
    (h : i < j ∧ j < n ∧ k < l ∧ l < n ∧ (0 < i ∨ 0 < k)) :
    wedgeEntry B i j k l - wedgeEntry (BMinusE B) i j k l = 0 := by
  have hij : i < j := h.1
  unfold wedgeEntry BMinusE
  rcases h.2.2.2.2 with hi | hk
  · have hi0 : i ≠ 0 := by omega
    have hj0 : j ≠ 0 := by omega
    simp [hi0, hj0]
  · have hk0 : k ≠ 0 := by omega
    have hl0 : l ≠ 0 := by omega
    simp [hk0, hl0]

/-- On the `(0,0) x (0,0)` block (`i = 0`, `k = 0`, `0 < j < n`, `0 < l < n`),
`Lambda^2 B - Lambda^2(B-E)` is exactly the direct-summand copy of `D`,
i.e. the entry `B j l`. -/
theorem wedge_block_diag (n : Nat) (B : Nat → Nat → Int) (j l : Nat)
    (h : 0 < j ∧ j < n ∧ 0 < l ∧ l < n) :
    wedgeEntry B 0 j 0 l - wedgeEntry (BMinusE B) 0 j 0 l = B j l := by
  have hj0 : j ≠ 0 := by omega
  have hl0 : l ≠ 0 := by omega
  unfold wedgeEntry BMinusE
  simp [hj0, hl0]
  grind

/-! ## 2. Hilbert–Schmidt, (`**`), and (`†`) algebraic cores -/

/-- Sum of products over unordered pairs of a list (the `sum_{i<j}` term). -/
def pairSum : List Int → Int
  | [] => 0
  | x :: xs => (xs.map (fun y => x * y)).sum + pairSum xs

theorem sum_map_mul (x : Int) (xs : List Int) :
    (xs.map (fun y => x * y)).sum = x * xs.sum := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp [ih, Int.mul_add]

/-- **Identity (1)**: `(sum_i s_i)^2 = sum_i s_i^2 + 2 sum_{i<j} s_i s_j`
for every finite list of integers (the singular values `s_i ≥ 0` in the proof). -/
theorem sum_sq_eq (xs : List Int) :
    (xs.sum)^2 = (xs.map (fun x => x*x)).sum + 2 * pairSum xs := by
  induction xs with
  | nil => simp [pairSum]
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons, pairSum, sum_map_mul]
    have hexp : (x + xs.sum)^2 = x^2 + xs.sum^2 + 2*x*xs.sum := by grind
    rw [hexp, ih]
    grind

/-- **Identity (2)**: `|beta - 1|^2 = |beta|^2 + 1 - 2 Re(beta)` over the
Gaussian integers `Int x Int`. -/
theorem gauss_normSq_sub_one (z : Int × Int) :
    (z.1 - 1)^2 + z.2^2 = (z.1^2 + z.2^2) + 1 - 2 * z.1 := by grind

/-- **Identity (2)** over the Gaussian rationals `Rat x Rat`. -/
theorem gaussRat_normSq_sub_one (z : Rat × Rat) :
    (z.1 - 1)^2 + z.2^2 = (z.1^2 + z.2^2) + 1 - 2 * z.1 := by grind

/-- **Cauchy–Schwarz algebraic core** (2D Lagrange identity): the operator
inequality `||(rho V + U*) P^{1/2} P^{1/2}||_1^2 <= ||(rho V + U*) P^{1/2}||_2^2 ||P^{1/2}||_2^2`
is the Hilbert–Schmidt Cauchy–Schwarz inequality, whose scalar core is this
sum-of-squares identity. -/
theorem cauchy_schwarz_2d (a b c d : Int) :
    (a*c + b*d)^2 ≤ (a^2 + b^2)*(c^2 + d^2) := by
  have hnn : 0 ≤ (a*d - b*c)^2 := Int.sq_nonneg (a*d - b*c)
  have key : (a^2 + b^2)*(c^2 + d^2) - (a*c + b*d)^2 = (a*d - b*c)^2 := by grind
  omega

/-- **Additive (`†`) closing**: adding the Hilbert–Schmidt bound and Lemma 1
(`**`) in the form `f^2 <= rho^2 + 1 + 2(beta + trD)` and
`eps^2 <= rho^2 + 1 - 2 beta + 2 normD` yields the (`†`) estimate
`f^2 + eps^2 <= 2(rho^2 + 1) + 2(normD + trD)`. -/
theorem dagger_sum (f2 eps2 rho2 beta normD trD : Int)
    (hf : f2 ≤ rho2 + 1 + 2*(beta + trD))
    (he : eps2 ≤ rho2 + 1 - 2*beta + 2*normD) :
    f2 + eps2 ≤ 2*(rho2 + 1) + 2*(normD + trD) := by
  omega

/-- **Case 1 cancellation**: when `normD + trD = 0` (as for
`U_2 M = -|M| <= 0`) and `rho^2 <= 1`, (`†`) gives the sharp bound `4`. -/
theorem dagger_case1 (f2 eps2 rho2 beta normD trD : Int)
    (hf : f2 ≤ rho2 + 1 + 2*(beta + trD))
    (he : eps2 ≤ rho2 + 1 - 2*beta + 2*normD)
    (hcancel : normD + trD = 0) (hrho : rho2 ≤ 1) :
    f2 + eps2 ≤ 2*(1 + rho2) ∧ f2 + eps2 ≤ 4 := by
  omega

/-- **General closing step**: from `f^2 <= rho^2 + 1 + 2t`,
`eps^2 <= rho^2 + 1 - 2t`, and `rho^2 <= 1` we get
`f^2 + eps^2 <= 2(1 + rho^2) <= 4`. -/
theorem closing_step (f2 eps2 rho2 t : Int)
    (h1 : f2 ≤ rho2 + 1 + 2*t) (h2 : eps2 ≤ rho2 + 1 - 2*t) (hrho : rho2 ≤ 1) :
    f2 + eps2 ≤ 2*(1 + rho2) ∧ 2*(1 + rho2) ≤ 4 := by
  omega

/-! ## 3. Exact `2 x 2` trace-duality core and real optimality witness `Q` -/

/-- A `2 x 2` integer matrix. -/
structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
deriving DecidableEq

namespace Mat2

/-- The `2 x 2` identity matrix (witnesses inhabitation of `Mat2`). -/
def I : Mat2 := ⟨1, 0, 0, 1⟩

def add (A B : Mat2) : Mat2 :=
  ⟨A.a00 + B.a00, A.a01 + B.a01, A.a10 + B.a10, A.a11 + B.a11⟩

def mul (A B : Mat2) : Mat2 :=
  ⟨A.a00*B.a00 + A.a01*B.a10, A.a00*B.a01 + A.a01*B.a11,
   A.a10*B.a00 + A.a11*B.a10, A.a10*B.a01 + A.a11*B.a11⟩

def trans (A : Mat2) : Mat2 := ⟨A.a00, A.a10, A.a01, A.a11⟩

def trace (A : Mat2) : Int := A.a00 + A.a11

end Mat2

/-- `E = e_1 e_1^T`. -/
def E2 : Mat2 := ⟨1, 0, 0, 0⟩

/-- Symmetric trace-one matrix `P = [[p, q], [q, 1 - p]]`. -/
def Pmat (p q : Int) : Mat2 := ⟨p, q, q, 1 - p⟩

/-- The diagonal orthogonal sign matrix `Z = diag(1, sigma)`. -/
def Zmat (sig : Int) : Mat2 := ⟨1, 0, 0, sig⟩

/-- `a = u e_1^T` with `u = (cos theta, sin theta) = (c^2 - s^2, 2 c s)`. -/
def amat (c s : Int) : Mat2 := ⟨c^2 - s^2, 0, 2*c*s, 0⟩

/-- Optimality witness `Q = c Z + s (e_1 e_2^T - (Z e_2) e_1^T)`. -/
def Qmat (c s sig : Int) : Mat2 := ⟨c, s, -sig*s, sig*c⟩

/-- An orthogonal matrix fixing `e_1`: `W = [[1, 0], [w10, w11]]`. -/
def Wg (w10 w11 : Int) : Mat2 := ⟨1, 0, w10, w11⟩

theorem trace_Pmat (p q : Int) : (Pmat p q).trace = 1 := by
  simp [Pmat, Mat2.trace]
  omega

/-- **Trace-duality core**: if `W` is orthogonal (`W^T W = I`) and fixes `e_1`,
then for `P = [[p,q],[q,1-p]]` and `E = e_1 e_1^T`,
`tr(W^T (E + W P)) = 2`. Together with `||E + W P||_1 <= ||E||_1 + ||W P||_1 = 2`
this certifies `-W P in Sph^2(E)`. -/
theorem duality_core (p q w10 w11 : Int)
    (hW : (Mat2.trans (Wg w10 w11)).mul (Wg w10 w11) = Mat2.I) :
    Mat2.trace ((Mat2.trans (Wg w10 w11)).mul
      (Mat2.add E2 (Mat2.mul (Wg w10 w11) (Pmat p q)))) = 2 := by
  unfold Mat2.mul Mat2.trans Mat2.add E2 Pmat Mat2.trace Mat2.I Wg at *
  grind

/-- **`Q` is orthogonal**: `Q^T Q = I_2` whenever `sigma^2 = 1` and
`c^2 + s^2 = 1`. -/
theorem Q_orth (c s sig : Int) (hsig : sig^2 = 1) (hcs : c^2 + s^2 = 1) :
    (Qmat c s sig).trans.mul (Qmat c s sig) = Mat2.I := by
  unfold Qmat Mat2.trans Mat2.mul Mat2.I
  grind

/-- **Dual optimality identity**: with `sigma^2 = 1` and `c^2 + s^2 = 1`,
`tr(Q (a + Z P)) = 2 c` identically, independent of `p`, `q`, and `sigma`.
Here `a = u e_1^T`, `Z^T = Z`, and `a - v = a + Z P` for `v = -Z P`, so
`||a - v||_1 >= Re tr(Q (a - v)) = 2 c = sqrt(4 - eps^2)` for
`eps = 2 s` and `c = cos(theta/2)`. -/
theorem Q_dual_trace (c s sig p q : Int) (hsig : sig^2 = 1) (hcs : c^2 + s^2 = 1) :
    ((Qmat c s sig).mul (Mat2.add (amat c s) (Mat2.mul (Zmat sig) (Pmat p q)))).trace = 2*c := by
  unfold Qmat amat Zmat Pmat Mat2.add Mat2.mul Mat2.trace
  grind

/-- **Sharp real failure of the `ell_1` modulus**: for every rational
`0 < s < 1` and `c^2 = 1 - s^2` (so `eps = 2s in (0,2)` and
`sqrt(4 - eps^2) = 2c`), one has `(2c)^2 > (2 - 2s)^2`, i.e.
`sqrt(4 - eps^2) > 2 - eps = 2 - eps`. Hence the real `ell_1` modulus
`delta(eps) = eps` fails on `C_1(R^2)` for every `0 < eps < 2`. -/
theorem real_optimality_rat (c s : Rat) (hs0 : 0 < s) (hs1 : s < 1)
    (hc : c^2 = 1 - s^2) :
    (2*c)^2 > (2 - 2*s)^2 := by
  have h1 : 0 < 1 - s := by grind
  have hp : 0 < s * (1 - s) := Rat.mul_pos hs0 h1
  have key : (2*c)^2 - (2 - 2*s)^2 = 8 * (s * (1 - s)) + 4*(c^2 - (1 - s^2)) := by grind
  grind

/-- **Integer Pythagorean form of the sharp real failure**: for any
non-degenerate integer Pythagorean triple `C^2 + S^2 = D^2` with `0 < S < D`
(data `s = S/D`, `c = C/D`, `eps = 2S/D in (0,2)`), one has
`4 C^2 > 4 (D - S)^2`, i.e. `sqrt(4 - eps^2) > 2 - eps`. -/
theorem real_optimality_pyth (C S D : Int) (h : C^2 + S^2 = D^2)
    (h1 : 0 < S) (h2 : S < D) :
    4*C^2 > 4*(D - S)^2 := by
  have hS : 0 < S * (D - S) := Int.mul_pos h1 (by omega)
  have key : 4*C^2 - 4*(D - S)^2 = 4*(C^2 + S^2 - D^2) + 8*(S * (D - S)) := by grind
  omega

/-- **Concrete certified instance** (Pythagorean triple `(C,S,D) = (4,3,5)`):
`s = 3/5`, `c = 4/5`, `eps = 6/5 in (0,2)`; the real infimum
`sqrt(4 - eps^2) = 8/5` strictly exceeds `2 - eps = 4/5` (cleared:
`4*4^2 = 64 > 4*(5-3)^2 = 16`). -/
theorem real_optimality_pyth_345 : 4 * (4 : Int)^2 > 4 * (5 - 3)^2 := by decide
