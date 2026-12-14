import Mathlib

/-!
# Hankel functionals and the power substitution `(1 - e^{-x^α})^{1/α}`

Gomilko–Tomilov (Adv. Math. 283 (2015), Appendix) asked whether `ψ ∈ BF` implies
`T_α ψ (x) := ψ(x^α)^{1/α} ∈ BF`; Batty–Gomilko–Tomilov (Adv. Math. 308 (2017), after
Proposition 3.3) record the case `α ∈ (1/2, 1)` as open, and Khor–Li (arXiv:2610.25278,
Remark 2.14) note that it was still open in October 2026.  The module
`BernsteinPowerSubstitutionCounterexample` treats `α` close to `1` through a first-order
expansion at `α = 1`.  This module isolates the positivity statement that turns an explicit
finite combination of derivatives at one point into an obstruction at a *fixed* exponent.

## Representation used

Mathlib has neither the class of Bernstein functions nor Bernstein's theorem on completely
monotone functions.  We therefore work with the Laplace representation of the derivative:
`HasLaplaceBernsteinRep h` says that there is a positive measure `σ` on `ℝ`, concentrated on
`[0, ∞)`, such that for every `x > 0` the function `s ↦ e^{-xs}` is `σ`-integrable and
`h'(x) = ∫ e^{-xs} dσ(s)`.  An atom of `σ` at `0` accounts for the drift.  By Bernstein's theorem
every Bernstein function has this property (the converse direction is not needed here); this
implication is quoted, not formalised.

## Main statements

* `iteratedDeriv_succ_eq_moment` : under the representation,
  `h^{(k+1)}(x) = ∫ (-s)^k e^{-xs} dσ(s)` for all `x > 0` and `k`
  (differentiation under the integral sign, with an explicit integrable majorant);
* `hankelFunctional_eq_integral` : for every real polynomial `q(s) = ∑_{j ≤ d} q_j s^j`,
  `Φ_{m,q}(h) := ∑_{i,j ≤ d} q_i q_j (-1)^{i+j} h^{(i+j+1)}(m) = ∫ q(s)^2 e^{-ms} dσ(s)`;
* `hankelFunctional_nonneg` : hence `Φ_{m,q}(h) ≥ 0`;
* `not_hasLaplaceBernsteinRep_of_hankelFunctional_neg` : a negative value of `Φ_{m,q}`
  excludes the representation;
* `not_hasLaplaceBernsteinRep_powerSubst_of_certificate` : the specialisation to
  `g(x) = (1 - e^{-x^{α₀}})^{1/α₀}` with the explicit rational data `α₀ = 961/1000`, `m₀ = 75`,
  and the integer coefficient vector `qCert` of degree `75` (entries with at most 101 decimal digits).
* `contDiffOn_powerSubst`, `hasDerivAt_iteratedDeriv_powerSubst` : `g` is `C^n` on `(0, ∞)` and
  its Lean iterated derivatives there are the classical ones; `qCert_eq_list` identifies `qCert`
  with the stored integer vector.

## What is not proved in Lean

The sign `Φ_{m₀,q}(g) < 0` for the explicit data is the hypothesis of the last theorem.  It is
established outside Lean by a validated interval (ball) arithmetic computation of the Taylor
coefficients of `g` at `m₀` (Arb, via python-flint, cross-checked with mpmath interval
arithmetic); see the script `scripts/exp_bernstein_critical_alpha.py` in the accompanying
repository.  That the quantity computed there is the one appearing in the hypothesis is
formalised: `g` is `C^n` on `(0, ∞)` for every `n` (`contDiffOn_powerSubst`,
`contDiffAt_powerSubst_cert`), each `iteratedDeriv k g` has derivative `iteratedDeriv (k+1) g` at
every `x > 0` (`hasDerivAt_iteratedDeriv_powerSubst`), so Lean's iterated derivatives at `m₀` are
the classical ones, and `qCert` is the integer vector `qCertList` (`qCert_eq_list`,
`qCert_eq_zero_of_lt`).  The numerical value of the derivatives, i.e. the sign itself, is not
proved in Lean.
-/

namespace OperatorTheoryNotes.BernsteinExplicitRationalAlphaBound

open Real MeasureTheory Set Filter Topology

/-- Laplace representation of the derivative: `h' (x) = ∫ e^{-xs} dσ(s)` for `x > 0`, with `σ`
a positive measure concentrated on `[0, ∞)`.  Every Bernstein function has this property by
Bernstein's theorem (not formalised here). -/
def HasLaplaceBernsteinRep (h : ℝ → ℝ) : Prop :=
  ∃ σ : Measure ℝ, (∀ᵐ s ∂σ, 0 ≤ s) ∧
    ∀ x : ℝ, 0 < x → Integrable (fun s => Real.exp (-(x * s))) σ ∧
      HasDerivAt h (∫ s, Real.exp (-(x * s)) ∂σ) x

/-- The signed moments `∫ (-s)^k e^{-xs} dσ(s)`. -/
noncomputable def signedMoment (σ : Measure ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∫ s, (-s) ^ k * Real.exp (-(x * s)) ∂σ

/-- The finite Hankel functional
`Φ_{m,q}(h) = ∑_{i,j ≤ d} q_i q_j (-1)^{i+j} h^{(i+j+1)}(m)`. -/
noncomputable def hankelFunctional (h : ℝ → ℝ) (m : ℝ) (d : ℕ) (q : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
    q i * q j * (-1) ^ (i + j) * iteratedDeriv (i + j + 1) h m

/-- Elementary bound `s^n e^{-xs} ≤ n! (2/x)^n e^{-xs/2}` for `s ≥ 0`, `x > 0`. -/
lemma pow_mul_exp_le {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (n : ℕ) :
    s ^ n * Real.exp (-(x * s)) ≤
      (n.factorial * (2 / x) ^ n) * Real.exp (-((x / 2) * s)) := by
  have ht0 : 0 ≤ x * s / 2 := by positivity
  have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hfac : (x * s / 2) ^ n ≤ n.factorial * Real.exp (x * s / 2) := by
    have h1 := Real.pow_div_factorial_le_exp (x * s / 2) ht0 n
    rw [div_le_iff₀ hpos] at h1
    linarith
  have hs2 : 2 / x * (x * s / 2) = s := by field_simp
  have hpow : s ^ n = (2 / x) ^ n * (x * s / 2) ^ n := by
    rw [← mul_pow, hs2]
  have hexp : Real.exp (-(x * s)) = Real.exp (-(x * s / 2)) * Real.exp (-((x / 2) * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hA : 0 ≤ (2 / x) ^ n := by positivity
  have hE : 0 < Real.exp (-((x / 2) * s)) := Real.exp_pos _
  have hE2 : 0 < Real.exp (-(x * s / 2)) := Real.exp_pos _
  have hinv : Real.exp (x * s / 2) * Real.exp (-(x * s / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc s ^ n * Real.exp (-(x * s))
      = (2 / x) ^ n * ((x * s / 2) ^ n * Real.exp (-(x * s / 2))) *
          Real.exp (-((x / 2) * s)) := by
        rw [hpow, hexp]; ring
    _ ≤ (2 / x) ^ n * ((n.factorial * Real.exp (x * s / 2)) * Real.exp (-(x * s / 2))) *
          Real.exp (-((x / 2) * s)) := by gcongr
    _ = (n.factorial * (2 / x) ^ n) * Real.exp (-((x / 2) * s)) := by
        rw [mul_assoc (n.factorial : ℝ), hinv]; ring

variable {σ : Measure ℝ}

/-- Integrability of `|s|^n e^{-xs}` for `x > 0`, from integrability of all `e^{-ys}`, `y > 0`. -/
lemma integrable_abs_pow_mul_exp (hσ : ∀ᵐ s ∂σ, 0 ≤ s)
    (hint : ∀ y : ℝ, 0 < y → Integrable (fun s => Real.exp (-(y * s))) σ)
    {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Integrable (fun s => |s| ^ n * Real.exp (-(x * s))) σ := by
  refine Integrable.mono' ((hint (x / 2) (by positivity)).const_mul
    (n.factorial * (2 / x) ^ n)) ?_ ?_
  · exact (by fun_prop : Continuous fun s : ℝ => |s| ^ n * Real.exp (-(x * s))).aestronglyMeasurable
  · filter_upwards [hσ] with s hs
    rw [abs_of_nonneg hs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_mul_exp_le hx hs n

/-- Any measurable integrand dominated by `|s|^n e^{-xs}` is integrable. -/
lemma integrable_of_le_abs_pow_mul_exp (hσ : ∀ᵐ s ∂σ, 0 ≤ s)
    (hint : ∀ y : ℝ, 0 < y → Integrable (fun s => Real.exp (-(y * s))) σ)
    {x : ℝ} (hx : 0 < x) (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hle : ∀ s, ‖f s‖ ≤ |s| ^ n * Real.exp (-(x * s))) : Integrable f σ :=
  Integrable.mono' (integrable_abs_pow_mul_exp hσ hint hx n) hf.aestronglyMeasurable
    (ae_of_all _ hle)

lemma norm_neg_pow_mul_exp (s x : ℝ) (k : ℕ) :
    ‖(-s) ^ k * Real.exp (-(x * s))‖ = |s| ^ k * Real.exp (-(x * s)) := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _)]

/-- Differentiation under the integral sign: `d/dx ∫ (-s)^k e^{-xs} dσ = ∫ (-s)^{k+1} e^{-xs} dσ`
at every `x₀ > 0`. -/
theorem hasDerivAt_signedMoment (hσ : ∀ᵐ s ∂σ, 0 ≤ s)
    (hint : ∀ y : ℝ, 0 < y → Integrable (fun s => Real.exp (-(y * s))) σ)
    (k : ℕ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt (signedMoment σ k) (signedMoment σ (k + 1) x₀) x₀ := by
  have hball : Metric.ball x₀ (x₀ / 2) ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (by positivity)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := σ)
    (F := fun x s => (-s) ^ k * Real.exp (-(x * s)))
    (F' := fun x s => (-s) ^ (k + 1) * Real.exp (-(x * s)))
    (bound := fun s => |s| ^ (k + 1) * Real.exp (-((x₀ / 2) * s)))
    (x₀ := x₀) hball
    (Eventually.of_forall fun x =>
      (by fun_prop : Continuous fun s : ℝ => (-s) ^ k * Real.exp (-(x * s))).aestronglyMeasurable)
    (integrable_of_le_abs_pow_mul_exp hσ hint hx₀ k (by fun_prop)
      (fun s => (norm_neg_pow_mul_exp s x₀ k).le))
    ((by fun_prop : Continuous fun s : ℝ =>
      (-s) ^ (k + 1) * Real.exp (-(x₀ * s))).aestronglyMeasurable)
    (by
      filter_upwards [hσ] with s hs x hx
      rw [norm_neg_pow_mul_exp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hx' : x₀ / 2 < x := by
        have := Metric.mem_ball.mp hx
        rw [Real.dist_eq] at this
        have := (abs_lt.mp this).1
        linarith
      nlinarith)
    (integrable_abs_pow_mul_exp hσ hint (by positivity) (k + 1))
    (ae_of_all _ fun s x _ => by
      have h1 : HasDerivAt (fun y => (-s) ^ k * Real.exp (y * (-s)))
          ((-s) ^ k * (Real.exp (x * (-s)) * (-s))) x :=
        ((hasDerivAt_mul_const (-s)).exp).const_mul _
      simp only [mul_neg] at h1
      convert h1 using 1
      ring)
  exact key.2

/-- Under the Laplace representation, `h^{(k+1)}(x) = ∫ (-s)^k e^{-xs} dσ(s)` for `x > 0`. -/
theorem iteratedDeriv_succ_eq_moment {h : ℝ → ℝ} (hσ : ∀ᵐ s ∂σ, 0 ≤ s)
    (hrep : ∀ x : ℝ, 0 < x → Integrable (fun s => Real.exp (-(x * s))) σ ∧
      HasDerivAt h (∫ s, Real.exp (-(x * s)) ∂σ) x)
    (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (k + 1) h x = signedMoment σ k x := by
  have hint : ∀ y : ℝ, 0 < y → Integrable (fun s => Real.exp (-(y * s))) σ :=
    fun y hy => (hrep y hy).1
  rw [iteratedDeriv_succ']
  induction k generalizing x with
  | zero =>
    rw [iteratedDeriv_zero, (hrep x hx).2.deriv]
    simp [signedMoment]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (deriv h) =ᶠ[𝓝 x] signedMoment σ k :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => ih hy
    rw [hev.deriv_eq, (hasDerivAt_signedMoment hσ hint k hx).deriv]

lemma neg_one_pow_mul_neg_pow (s : ℝ) (n : ℕ) : (-1 : ℝ) ^ n * (-s) ^ n = s ^ n := by
  rw [← mul_pow, neg_one_mul, neg_neg]

/-- The Hankel functional is the integral of `q(s)^2 e^{-ms}` against the representing
measure. -/
theorem hankelFunctional_eq_integral {h : ℝ → ℝ} (hσ : ∀ᵐ s ∂σ, 0 ≤ s)
    (hrep : ∀ x : ℝ, 0 < x → Integrable (fun s => Real.exp (-(x * s))) σ ∧
      HasDerivAt h (∫ s, Real.exp (-(x * s)) ∂σ) x)
    {m : ℝ} (hm : 0 < m) (d : ℕ) (q : ℕ → ℝ) :
    hankelFunctional h m d q =
      ∫ s, (∑ i ∈ Finset.range (d + 1), q i * s ^ i) ^ 2 * Real.exp (-(m * s)) ∂σ := by
  have hint : ∀ y : ℝ, 0 < y → Integrable (fun s => Real.exp (-(y * s))) σ :=
    fun y hy => (hrep y hy).1
  have hI : ∀ n : ℕ, Integrable (fun s => s ^ n * Real.exp (-(m * s))) σ := fun n =>
    integrable_of_le_abs_pow_mul_exp hσ hint hm n (by fun_prop) (fun s => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)])
  have hterm : ∀ i j : ℕ, q i * q j * (-1) ^ (i + j) * iteratedDeriv (i + j + 1) h m =
      ∫ s, q i * q j * (s ^ (i + j) * Real.exp (-(m * s))) ∂σ := by
    intro i j
    rw [iteratedDeriv_succ_eq_moment hσ hrep (i + j) hm, signedMoment,
      ← integral_const_mul]
    congr 1
    funext s
    linear_combination (q i * q j * Real.exp (-(m * s))) * neg_one_pow_mul_neg_pow s (i + j)
  unfold hankelFunctional
  simp_rw [hterm]
  have hpt : ∀ s : ℝ, (∑ i ∈ Finset.range (d + 1), q i * s ^ i) ^ 2 * Real.exp (-(m * s)) =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        q i * q j * (s ^ (i + j) * Real.exp (-(m * s))) := by
    intro s
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_add]
    ring
  symm
  calc ∫ s, (∑ i ∈ Finset.range (d + 1), q i * s ^ i) ^ 2 * Real.exp (-(m * s)) ∂σ
      = ∫ s, ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
          q i * q j * (s ^ (i + j) * Real.exp (-(m * s))) ∂σ := by
        congr 1; funext s; exact hpt s
    _ = ∑ i ∈ Finset.range (d + 1), ∫ s, ∑ j ∈ Finset.range (d + 1),
          q i * q j * (s ^ (i + j) * Real.exp (-(m * s))) ∂σ :=
        integral_finsetSum _ (fun i _ => integrable_finsetSum _
          (fun j _ => (hI (i + j)).const_mul (q i * q j)))
    _ = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
          ∫ s, q i * q j * (s ^ (i + j) * Real.exp (-(m * s))) ∂σ :=
        Finset.sum_congr rfl (fun i _ =>
          integral_finsetSum _ (fun j _ => (hI (i + j)).const_mul (q i * q j)))

/-- Positivity of the Hankel functional on functions with a Laplace representation of the
derivative (in particular, by Bernstein's theorem, on Bernstein functions). -/
theorem hankelFunctional_nonneg {h : ℝ → ℝ} (hh : HasLaplaceBernsteinRep h)
    {m : ℝ} (hm : 0 < m) (d : ℕ) (q : ℕ → ℝ) : 0 ≤ hankelFunctional h m d q := by
  obtain ⟨σ, hσ, hrep⟩ := hh
  rw [hankelFunctional_eq_integral hσ hrep hm d q]
  exact integral_nonneg fun s => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

/-- A negative value of one Hankel functional excludes the Laplace representation. -/
theorem not_hasLaplaceBernsteinRep_of_hankelFunctional_neg {h : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    {d : ℕ} {q : ℕ → ℝ} (hneg : hankelFunctional h m d q < 0) : ¬ HasLaplaceBernsteinRep h :=
  fun hh => absurd (hankelFunctional_nonneg hh hm d q) (not_le.mpr hneg)

/-- The power substitution `g_α(x) = (1 - e^{-x^α})^{1/α}` of `ψ(x) = 1 - e^{-x}`. -/
noncomputable def powerSubst (α : ℝ) (x : ℝ) : ℝ :=
  (1 - Real.exp (-(x ^ α))) ^ (1 / α)

/-! ## The explicit data of the interval certificate -/

/-- The exponent `α₀ = 961/1000`. -/
noncomputable def alpha0 : ℝ := 961 / 1000

/-- The evaluation point `m₀ = 75`. -/
noncomputable def m0 : ℝ := 75

/-- The degree of the certificate polynomial. -/
def dCert : ℕ := 75

/-- Integer coefficients `q_0, …, q_75` of the certificate polynomial (lowest degree first). -/
def qCertList : List ℤ :=
  [283546876993370421150771317809760643562533575666206994199909860767601413114400644588,
    -15598241114008451686182606618843351972515765749788885121799194347473149640701349908584,
    420993715049534163017965629102475885208528717128330929677174069495137948043083322098076,
    -7429534769645658336632087387849542381897261275543911061448986575655074520183296089329140,
    96396870825980803196576031699607739703915830515853365362365816195826569588599565220119746,
    -980300221666776777302642904409383705648927798612788945864680450776179693700645868220094142,
    8133877856488993026926977207737911322914089472774754804696977226918701602802663051687411779,
    -56596764873769894519080827771198521876179680354491761627624049941369461826859926757571845301,
    336839598503172117650400665116074643185260448247539805502130764161659589450641756759211202395,
    -1740172658137701638199125937164421576093368167753661853771810426355785380101644747547784166470,
    7891623537631168548874289095714108725952404165812733962475802833542784514530357166161484426946,
    -31685569848989721156353474302776214241300641973609863752434378117675552553188799552623774489069,
    113361189664641534803870256820209469656412642380648543023686587443266707087627612848897872776452,
    -363026732811099147596466957054966108693104707055277173277496538878668937342314262689671953561902,
    1043345211225690121785217564290827452177657049444637149657655546900893434193748525411938527653286,
    -2692346969097197979423743239624630699867956826775529755579203742560304558453694355475262455225548,
    6222416462431447507061119729854812437933273469725809010710480193267629322803685978230120965415089,
    -12786207803745686729524046047682999050972472728378507940036726180962976969970110012401594745314091,
    22975759722459271362164738450756492257980738783073166607318646906809597117809017723095075204304040,
    -34720029439744490562570941258255444931770789546438380271935925646676960981048051030519757171771340,
    39317225413164089295116322161893283771135772477810669086713278577562323431800481151890319826530504,
    -15712427800532776449845071554494112370052444905189182351821384673457860127535601810361775194606147,
    -75426374657091373717032254448566381219121024497911377492585107584476487092629104852678209917379357,
    294433417450693807033966527336171364205422676400053842397845733538770308789168545287137151396049324,
    -717613021578063713688266156741766698430039845877484432960889892590094017354478259559129575635546506,
    1420909450429223005210231636413242156531856933301804679476135720855256896159657068201697588544927754,
    -2452820370800259285536710534657918809762528088262235254178034245203487940382760921776650729719327417,
    3803372877857466568894360698418115208550153127659975097132086267760353261677255798146546298045399997,
    -5381473416976826279622541204683941771684993933595966255431260196199659536449276369169938424781943105,
    7013786152412675517004094902274118628613628533528981756282220561519902032060421360346656427057564728,
    -8472226750188503318040252370768471381621226544027323882157000880854985675943574834418698915861737055,
    9525686848819415794407327920992152597888665302248267418833698794478665350037486528573414723349254035,
    -10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9824741672438891687134668023273467013004608180691302596362022204654521699861535738442214526104961671,
    -9049695842758622985483645161614187284289792901813431995603369924296162012266676675581842901802080483,
    7825955338128649386462794792388436270832269478492677602047663848572083733589156925950194459758147839,
    -6360562693176226643493523786909183037429661061904006387077510448825730589085275336086445477799233176,
    4862567402005851306032187747618782769556879259310906654132637709151075913118710663007027733061993638,
    -3498779957644413743400909286207704731898817671072287464242137924481060107833708674029446360034138058,
    2370514810530811793069651892951988519467896152555308747840491266418617224815551845237829212411950113,
    -1512768813250090998616896526353964035558639678129041800491074774219680075025828763987159801444424792,
    909445115773590198286324732848113796842748092476414472861868486184719637797970189089834164056663785,
    -515075393628785174259782997561034047605504096124451285621314639667646363739864249974999415446579052,
    274802812462262039644219500071230009899366124442148359518780754937293825736839010076576921583485539,
    -138084411099630012005878643448647296831092779309760840813105267473775351484134793114521451677813052,
    65329699371160068502798060092740461421039588950047245915184941537669153172502359059874905107672777,
    -29089826978106501975956946990480590595747123679578661665112953107003567354571552085906677423401068,
    12184561878041322998810919592830895341026938341103439214087776415958454498626010520038613947814597,
    -4797791101643093487562274460731432887907120077193830469408362130265742988375105932531602374620035,
    1774631138733516189122868813125654152413378365402685893479940719804772566838530840429748641584657,
    -616067604571498978558630888730737481908640761210254098856756488705915144615302865674138327706780,
    200521992784379777450851636414592795083072575495957801702269164566527014262330845720833821620045,
    -61123164745000813639218479839314395449505737312815012928675225936699354677665966844014634027042,
    17425601806348041512068968213738863445492602787356481632170748227564149309678642058561159067619,
    -4639378815308451410001639719008715948196744826787020659742636689937793984275400075764999443763,
    1151567156259653841980272135846923812959090350716640496006068881503171588120827867616467188589,
    -265979469757802020423821437001667727907201341565151480478671317120079013103012980844983439585,
    57042713954124761519310183995282607618605809165726520465916416462758320698813095107387500292,
    -11331440380510639871564206839378446043114534606629082409587740822331551434409651084833864537,
    2079211630703818587539785349496971833235468081910049315843251948876446271044883092081483741,
    -351291877731685623099885794011433064022007433731942845053137214818357287469618064215876400,
    54452870903592522072280897530184741118569313283351527785729598965312436617510489000120836,
    -7711598646876779693165744410815844832927639221861317457515371057253647553982362639881461,
    992967547696220297609130369136478756328622064423330857736894765449500157961727756267294,
    -115592148929795900196145577440414448628107874283502911863208887761129308215194204847645,
    12083888446859706632996980574782343808920772088362974844105315110864424950310340275852,
    -1125306942038364450218763960756000364689591436367268672137337480389005105217297951672,
    92439511307362102992679048203203753693737477161186519831745987517172878993021192125,
    -6617124716581915348089148931507986253750119134343926707902822000350521370049236751,
    406406825065658066033402282199538088824418915433209857796123214750670884339121517,
    -20983070294292423906965613909620304447241960856224777719240055709254986585677478,
    885619580574844597129872324077425238835657086485793633661870932433282442124106,
    -29339459913935069749543540235500364304585506263358850231667490441603858440149,
    715381459291694759264473264816451330634363019095852202264981399036959140186,
    -11413831428029648782130961655085188155403133889913569788018714638720570724,
    89386577748940534964534109295424014405079853095379167075379166087125180]

theorem qCertList_length : qCertList.length = dCert + 1 := by decide

/-- The certificate coefficients as a function `ℕ → ℝ` (zero beyond the degree). -/
noncomputable def qCert (i : ℕ) : ℝ := ((qCertList.getD i 0 : ℤ) : ℝ)

theorem m0_pos : 0 < m0 := by
  unfold m0; norm_num

set_option maxRecDepth 20000 in
/-- Conditional obstruction at the explicit exponent `961/1000`. If the explicit Hankel
functional is negative (the content of the interval-arithmetic certificate in the script
`exp_bernstein_critical_alpha.py`, which is not proved in Lean), then `powerSubst alpha0` has no
Laplace representation of its derivative, hence by Bernstein's theorem it is not a Bernstein
function. -/
theorem not_hasLaplaceBernsteinRep_powerSubst_of_certificate
    (hcert : hankelFunctional (powerSubst alpha0) m0 dCert qCert < 0) :
    ¬ HasLaplaceBernsteinRep (powerSubst alpha0) :=
  not_hasLaplaceBernsteinRep_of_hankelFunctional_neg (h := powerSubst alpha0) (m := m0)
    (d := dCert) (q := qCert) m0_pos hcert

/-! ## Smoothness of the power substitution on `(0, ∞)`

For `x > 0` the map `x ↦ x^α` is smooth, `u ↦ 1 - e^{-u}` is smooth and positive for `u > 0`, and
`v ↦ v^{1/α}` is smooth on `(0, ∞)`. Hence `powerSubst α` is `C^n` on `(0, ∞)` for every `n` and
every real `α`, and Lean's `iteratedDeriv k (powerSubst α) x` at `x > 0` is the classical `k`-th
derivative: each iterated derivative has a genuine derivative at `x`, equal to the next one, so
Mathlib's junk value `0` for non-differentiable functions never enters the Hankel functional. -/

/-- `powerSubst α` is `C^n` at every `x > 0`, for every order `n` and every real `α`. -/
theorem contDiffAt_powerSubst (α : ℝ) {n : WithTop ℕ∞} {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ n (powerSubst α) x := by
  have h1 : ContDiffAt ℝ n (fun y : ℝ => y ^ α) x := Real.contDiffAt_rpow_const_of_ne hx.ne'
  have h2 : ContDiffAt ℝ n (fun y : ℝ => 1 - Real.exp (-(y ^ α))) x :=
    contDiffAt_const.sub (Real.contDiff_exp.contDiffAt.comp x h1.neg)
  have hpos : 0 < 1 - Real.exp (-(x ^ α)) := by
    have hxa : 0 < x ^ α := Real.rpow_pos_of_pos hx α
    have : Real.exp (-(x ^ α)) < 1 := by
      simpa using Real.exp_lt_exp.mpr (show -(x ^ α) < 0 by linarith)
    linarith
  exact (Real.contDiffAt_rpow_const_of_ne (p := 1 / α) hpos.ne').comp x h2

/-- `powerSubst α` is `C^n` on `(0, ∞)`, for every order `n` and every real `α`. -/
theorem contDiffOn_powerSubst (α : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (powerSubst α) (Ioi 0) :=
  fun _ hx => (contDiffAt_powerSubst α hx).contDiffWithinAt

/-- The regularity actually needed by the certificate: `powerSubst α₀` is `C^{2d+1}` at `m₀`,
`d = dCert`, so all derivatives of order `≤ 2 d + 1 = 151` entering `Φ_{m₀,q}` are classical. -/
theorem contDiffAt_powerSubst_cert :
    ContDiffAt ℝ ((2 * dCert + 1 : ℕ) : WithTop ℕ∞) (powerSubst alpha0) m0 :=
  contDiffAt_powerSubst alpha0 m0_pos

/-- On `(0, ∞)` the global iterated derivative of `powerSubst α` coincides with the iterated
derivative computed inside `(0, ∞)`. -/
theorem iteratedDeriv_powerSubst_eq_within (α : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (powerSubst α) x = iteratedDerivWithin k (powerSubst α) (Ioi 0) x :=
  (iteratedDerivWithin_of_isOpen isOpen_Ioi hx).symm

/-- Each iterated derivative of `powerSubst α` is differentiable at every `x > 0`, with derivative
the next iterated derivative: `iteratedDeriv k (powerSubst α)` is the classical `k`-th
derivative on `(0, ∞)`. -/
theorem hasDerivAt_iteratedDeriv_powerSubst (α : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iteratedDeriv k (powerSubst α)) (iteratedDeriv (k + 1) (powerSubst α) x) x := by
  have hdiffW : DifferentiableOn ℝ (iteratedDerivWithin k (powerSubst α) (Ioi 0)) (Ioi 0) :=
    (contDiffOn_powerSubst α (n := ((k + 1 : ℕ) : WithTop ℕ∞))).differentiableOn_iteratedDerivWithin
      (by exact_mod_cast Nat.lt_succ_self k) (isOpen_Ioi.uniqueDiffOn)
  have hev : iteratedDerivWithin k (powerSubst α) (Ioi 0) =ᶠ[𝓝 x] iteratedDeriv k (powerSubst α) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => iteratedDerivWithin_of_isOpen isOpen_Ioi hy
  have hdiff : DifferentiableAt ℝ (iteratedDeriv k (powerSubst α)) x :=
    ((hdiffW x hx).differentiableAt (Ioi_mem_nhds hx)).congr_of_eventuallyEq hev.symm
  rw [iteratedDeriv_succ]
  exact hdiff.hasDerivAt

/-! ## The certificate vector -/

/-- `qCert` is exactly the integer vector `qCertList`: entry `i` for `i ≤ dCert`. -/
theorem qCert_eq_list (i : ℕ) (hi : i < qCertList.length) :
    qCert i = ((qCertList.get ⟨i, hi⟩ : ℤ) : ℝ) := by
  simp [qCert, List.getElem?_eq_getElem hi]

/-- `qCert` vanishes beyond the degree `dCert`. -/
theorem qCert_eq_zero_of_lt {i : ℕ} (hi : dCert < i) : qCert i = 0 := by
  have : qCertList.length ≤ i := by rw [qCertList_length]; omega
  simp [qCert, List.getElem?_eq_none this]

/-- The leading coefficient of the certificate polynomial is the integer stored last. -/
theorem qCert_dCert :
    qCert dCert = 89386577748940534964534109295424014405079853095379167075379166087125180 := by
  rw [qCert_eq_list dCert (by rw [qCertList_length]; omega)]
  norm_num [qCertList, dCert]

end OperatorTheoryNotes.BernsteinExplicitRationalAlphaBound
