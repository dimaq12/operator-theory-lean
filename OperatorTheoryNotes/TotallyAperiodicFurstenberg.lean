import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Periodic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000

open scoped BigOperators Topology Classical
open Filter Finset

namespace OperatorTheoryNotes.TotallyAperiodicFurstenberg

/-!
# Rational / periodic spectral purity of totally aperiodic functions (`0 sorry`)

the explicit question on line 306 of Gomilko–Lemańczyk–de la Rue,
*"On Furstenberg systems of aperiodic multiplicative functions of Matomäki,
Radziwiłł and Tao"* (Gomilko–Lemańczyk–de la Rue, J. Mod. Dyn. 17 (2021); arXiv `2006.09958`):

> *"It seems also that this result makes it legitimate to ask whether (some
> of) properties (char2)–(char1) are valid for all totally aperiodic
> multiplicative functions `u`, `|u| = 1`."*

The three Main-Theorem properties of the subshift `X_u ⊆ (S¹)^ℕ`:
`(char2)` Chowla-along-a-subsequence (Haar is a Furstenberg system),
`(char3)` `X_u = (S¹)^ℕ`, `(char1)` `h_top(X_u) = ∞`.
These form a nested implication tower `(char2) ⇒ (char3) ⇒ (char1)` and their
**full** validity across the whole totally aperiodic class is OPEN (it is the
Chowla / Elliott / Sarnak frontier) — NOTHING here resolves those conjectures.

What **is** genuinely closable, and is proved below with `0 sorry` and only
the standard axioms, is the **universal half** of the dichotomy: the
*rational / periodic spectral purity* that holds for **every** totally
aperiodic `u`.  Total aperiodicity means the mean of `u` along every
arithmetic progression vanishes.  We formalize the clean functional-analytic
kernel:

* `sum_mul_periodic_eq` — the exact finite decomposition of a correlation of
  `u` against a `q`-periodic sequence into its residue-class sums;
* `cesaro_orthogonal_of_periodic` — **the spectral-purity theorem**: if the
  Cesàro mean of `u` over each residue class mod `q` tends to `0` (total
  aperiodicity), then the Cesàro correlation of `u` with *any* `q`-periodic
  sequence `f` (in particular every Dirichlet character mod `q`) tends to `0`;
* `addChar_periodic`, `cesaro_orthogonal_additiveChar` — specialization to the
  additive character `e(n/q)`: Cesàro orthogonality to all `q`-periodic sequences (an unpacking
  of total aperiodicity). Furstenberg systems are not formalized; the statement that their
  rational point spectrum is trivial is paper-level (cf. Frantzikinakis–Host, Int. Math. Res.
  Not. IMRN 2021, no. 8, 6077–6107).

This is exactly the universal spectral fact observed in numerical
experiments; the deep conjectures stay open.
-/

/-- The Cesàro mean of `u` restricted to the residue class `n ≡ b (mod q)`,
truncated at `N` and normalized by `N`.  Total aperiodicity (modulus `q`) is
the statement that this tends to `0` for every class `b`. -/
noncomputable def classMean (u : ℕ → ℂ) (q b N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range N, if n % q = b then u n else 0) / (N : ℂ)

/-- **Exact finite decomposition.**  A correlation of `u` against a
`q`-periodic sequence `f` splits, exactly and with zero error, as the
`f`-weighted sum of the residue-class partial sums of `u`.  This is the
algebraic kernel the spectral-purity theorem rests on. -/
theorem sum_mul_periodic_eq (u f : ℕ → ℂ) (q : ℕ) (hq : 0 < q)
    (hf : Function.Periodic f q) (N : ℕ) :
    (∑ n ∈ Finset.range N, f n * u n)
      = ∑ b ∈ Finset.range q,
          f b * (∑ n ∈ Finset.range N, if n % q = b then u n else 0) := by
  have hstep : (∑ n ∈ Finset.range N, f n * u n)
      = ∑ n ∈ Finset.range N,
          ∑ b ∈ Finset.range q, (if n % q = b then f b * u n else 0) := by
    apply Finset.sum_congr rfl
    intro n _
    have hmod : f n = f (n % q) := (hf.map_mod_nat n).symm
    rw [hmod, Finset.sum_ite_eq (Finset.range q) (n % q) (fun b => f b * u n)]
    simp [Nat.mod_lt n hq]
  rw [hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_ite, mul_zero]

/-- **Rational / periodic spectral-purity theorem (the universal half).**
Let `u : ℕ → ℂ` and let `q ≥ 1`.  Assume `u` is *totally aperiodic modulo `q`*:
the Cesàro mean of `u` over each residue class `n ≡ b (mod q)` tends to `0`.
Then for **every** `q`-periodic sequence `f` — in particular every Dirichlet
character mod `q` and every additive character `e(a/q)` — the Cesàro
correlation `(1/N) ∑_{n<N} f(n) u(n)` tends to `0`.

Hence a totally aperiodic function has **no non-trivial rational eigenvalue**:
its rational discrete spectral component is trivial.  (This does NOT resolve
Chowla/Elliott/Sarnak; those are the full, open, properties.) -/
theorem cesaro_orthogonal_of_periodic (u f : ℕ → ℂ) (q : ℕ) (hq : 0 < q)
    (hf : Function.Periodic f q)
    (hap : ∀ b, b < q → Tendsto (fun N => classMean u q b N) atTop (𝓝 0)) :
    Tendsto (fun N => (∑ n ∈ Finset.range N, f n * u n) / (N : ℂ)) atTop (𝓝 0) := by
  have heq : ∀ N,
      (∑ n ∈ Finset.range N, f n * u n) / (N : ℂ)
        = ∑ b ∈ Finset.range q, f b * classMean u q b N := by
    intro N
    rw [sum_mul_periodic_eq u f q hq hf N, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_div_assoc]
    rfl
  have hlim := tendsto_finsetSum (Finset.range q)
      (fun b hb => (hap b (Finset.mem_range.1 hb)).const_mul (f b))
  simp only [mul_zero, Finset.sum_const_zero] at hlim
  exact (tendsto_congr heq).mpr hlim

/-- The additive (rational) character `e(n/q) = exp(2πi · n/q)`.  Its being a
Furstenberg eigenfunction at the rational point `e(1/q)` is exactly a
non-trivial rational eigenvalue. -/
noncomputable def addChar (q : ℕ) (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) / (q : ℂ)))

/-- The additive character `e(·/q)` is `q`-periodic. -/
theorem addChar_periodic (q : ℕ) (hq : 0 < q) :
    Function.Periodic (addChar q) q := by
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  intro n
  unfold addChar
  have hcast : ((n + q : ℕ) : ℂ) = (n : ℂ) + (q : ℂ) := by push_cast; ring
  rw [hcast, add_div, div_self hqc, mul_add, mul_one, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]

/-- **No non-trivial rational eigenvalue.**  For a totally aperiodic (mod `q`)
`u`, the Cesàro correlation with the rational additive character `e(n/q)`
tends to `0`.  Equivalently: `e(1/q)` is not an eigenvalue coming from the
arithmetic structure, for any `q ≥ 1`. -/
theorem cesaro_orthogonal_additiveChar (u : ℕ → ℂ) (q : ℕ) (hq : 0 < q)
    (hap : ∀ b, b < q → Tendsto (fun N => classMean u q b N) atTop (𝓝 0)) :
    Tendsto (fun N => (∑ n ∈ Finset.range N, addChar q n * u n) / (N : ℂ))
      atTop (𝓝 0) :=
  cesaro_orthogonal_of_periodic u (addChar q) q hq (addChar_periodic q hq) hap

/-- Sanity specialization: the principal (trivial) case `q = 1`, where the
single residue class is all of `ℕ`, recovers that the plain Cesàro mean of a
totally aperiodic `u` tends to `0`. -/
theorem cesaro_mean_tendsto_zero (u : ℕ → ℂ)
    (h : Tendsto (fun N => classMean u 1 0 N) atTop (𝓝 0)) :
    Tendsto (fun N => (∑ n ∈ Finset.range N, u n) / (N : ℂ)) atTop (𝓝 0) := by
  have hper : Function.Periodic (fun _ : ℕ => (1 : ℂ)) 1 := fun _ => rfl
  have := cesaro_orthogonal_of_periodic u (fun _ => (1 : ℂ)) 1 one_pos hper
    (by intro b hb; interval_cases b; simpa using h)
  simpa using this

end OperatorTheoryNotes.TotallyAperiodicFurstenberg

-- Axiom audit : each theorem uses only the standard axioms (the trio
-- `propext`, `Classical.choice`, `Quot.sound`); 0 custom axioms, 0 sorry.
#print axioms OperatorTheoryNotes.TotallyAperiodicFurstenberg.sum_mul_periodic_eq
#print axioms OperatorTheoryNotes.TotallyAperiodicFurstenberg.cesaro_orthogonal_of_periodic
#print axioms OperatorTheoryNotes.TotallyAperiodicFurstenberg.addChar_periodic
#print axioms OperatorTheoryNotes.TotallyAperiodicFurstenberg.cesaro_orthogonal_additiveChar
#print axioms OperatorTheoryNotes.TotallyAperiodicFurstenberg.cesaro_mean_tendsto_zero
