# Zwart arXiv:2611.25759 — conjecture §2 Item 4 and §4 lacunarity

Lean module: `OperatorTheoryNotes/HorocycleConditionalBasis.lean` (axioms propext/Classical.choice/Quot.sound).

## Status

| Statement | Lean declaration | Status |
|---|---|---|
| Grünblum bound of a Schauder basis (Banach–Steinhaus) | `grunblumBound_of_schauder` | machine-checked |
| C₀-semigroup data force `T(t)φ = e^{μt}φ` for a generator eigenpair | `eigen_action_of_generator` | machine-checked |
| No C₀-semigroup with generator eigenpairs `(φ_k, μ_k)` (or `(φ_k, μ̄_k)`) for a conditional Schauder basis | `zwart_no_C0_semigroup_schauder` | machine-checked |
| Simultaneous blow-up of both candidate families at one common time | `zwart_conjecture_simultaneous` | machine-checked |
| Sign and complex unconditionality coincide | `complexUnconditional_iff_signUnconditional` | machine-checked |
| `e^{πμ_k} = e^{πμ̄_k} = e^{−π}(−1)^{k+1}` (0-indexed, `y_0 = 1`), i.e. `e^{−π}(−1)^k` in Zwart's 1-indexing | `cexp_mu_pi` | machine-checked |
| Window condition ⇒ bounded variation | `window_criterion` | machine-checked |
| Bounded variation ⇒ window condition | `window_of_variation_bounded` | machine-checked |
| Two-window equivalence | `window_criterion_iff` | machine-checked |
| Growth `Θ((log t)^{1/β})` of the variation for `log z_k = k^β` | — | numerical only (block LAC) |

## PAR
pass = True, checked k ≤ 14

## KRO (exact rational replay of `nested_windows`)
pass = True, trials = 18, worst residual/tolerance = 0.5000, π enclosure 1500 digits

## C0 (summing basis of c_0)

| k0 | n | t* | ‖x‖ | ‖x_ε‖ | ‖S(t*)x‖ | ‖S_cc(t*)x‖ | lower bound | generic-t ‖S x‖ |
|---|---|---|---|---|---|---|---|---|
| 5 | 6 | 1.371e-05 | 1.000 | 6.000 | 5.999918 | 5.999918 | 5.999698 | 3.6037 |
| 6 | 5 | 2.991e-11 | 1.000 | 5.000 | 5.000000 | 5.000000 | 5.000000 | 2.5694 |

## LAC (V(t) = Σ|e^{λ_{k+1}t} − e^{λ_k t}|, t ∈ [1, 1e14])

| sequence | sup V | V(t_max) | dV/dlog t | power exp | max window count |
|---|---|---|---|---|---|
| LMV y_{k+1}=y_k^2+1 | 3.0923 | 2.3501 | 0.0030 | 0.0014 | 1 |
| z_{k+1}=z_k^1.5, z_1=e | 4.9867 | 1.9835 | 0.0211 | 0.0063 | 2 |
| log z_k = k^2 | 4.9819 | 1.2824 | 0.0465 | 0.0158 | 2 |
| log z_k = k^1.5 | 8.1136 | 8.1136 | 0.1126 | 0.0239 | 4 |
| z_k = 2^k | 35.6292 | 32.3537 | 0.9329 | 0.0417 | 23 |
| z_k = e^{k/2} | 49.8835 | 42.4506 | 1.2966 | 0.0424 | 32 |
| z_k = k^2 | 929.8947 | 929.8947 | 84.0437 | 0.3559 | 9901 |

NaN count: 0. FINAL: PASS
