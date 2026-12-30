import Jump

/-!
Comparison of the two orientations of an edge. This is the local
inequality in the direct, three-duration proof of concavity.
-/

open Real

namespace MeasuredHeat

/-- Logarithm of a trial backward flow divided by the geometric mean
of the two reference flows. -/
noncomputable def angle (k h v : ℝ) : ℝ := log v - (log k + log h) / 2

/-- Derivative contribution before multiplication by the matrix entry. -/
noncomputable def edge (t a k h v K H V : ℝ) : ℝ :=
  t * (K*h - k*H) * (angle k h v - 1/2) - a * k*h * (V/v)

/-- Sum of the two oriented contributions. -/
noncomputable def pair (t a k h v K H V : ℝ) : ℝ :=
  edge t a k h v K H V + edge t a K H V k h v

private theorem pair_formula {k h v K H V : ℝ} (t a : ℝ)
    (hk : 0 < k) (hh : 0 < h) (hv : 0 < v)
    (hK : 0 < K) (hH : 0 < H) (hV : 0 < V) :
    let z := angle K H H - angle k h h
    let w := angle K H V - angle k h v
    let m := exp ((log k + log h + log K + log H) / 2)
    pair t a k h v K H V = 2*m*(t*w*sinh z - a*cosh w) := by
  let l := (log k + log h + log K + log H) / 2
  let z := angle K H H - angle k h h
  let w := angle K H V - angle k h v
  have z1 : exp l * exp z = k*H := by
    rw [← Real.exp_add, show l + z = log k + log H by unfold l z angle; ring,
      Real.exp_add, Real.exp_log hk, Real.exp_log hH]
  have z2 : exp l * exp (-z) = K*h := by
    rw [← Real.exp_add, show l + -z = log K + log h by unfold l z angle; ring,
      Real.exp_add, Real.exp_log hK, Real.exp_log hh]
  have w1 : exp l * exp w = k*h*(V/v) := by
    rw [← Real.exp_add, show l + w = log k + log h + (log V - log v)
      by unfold l w angle; ring, Real.exp_add, Real.exp_add, Real.exp_sub,
      Real.exp_log hk, Real.exp_log hh, Real.exp_log hV, Real.exp_log hv]
  have w2 : exp l * exp (-w) = K*H*(v/V) := by
    rw [← Real.exp_add, show l + -w = log K + log H + (log v - log V)
      by unfold l w angle; ring, Real.exp_add, Real.exp_add, Real.exp_sub,
      Real.exp_log hK, Real.exp_log hH, Real.exp_log hv, Real.exp_log hV]
  change pair t a k h v K H V = 2 * exp l * (t*w*sinh z - a*cosh w)
  have hs : 2 * exp l * sinh z = k*H - K*h := by
    rw [Real.sinh_eq]
    linear_combination z1 - z2
  have hc : 2 * exp l * cosh w = k*h*(V/v) + K*H*(v/V) := by
    rw [Real.cosh_eq]
    linear_combination w1 + w2
  calc
    pair t a k h v K H V = t*w*(k*H - K*h) - a*(k*h*(V/v) + K*H*(v/V)) := by
      unfold pair edge w
      ring
    _ = _ := by rw [← hs, ← hc]; ring

private theorem combine (t a b p q z w y : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p + q = 1) (hm : p*a^2 + q*b^2 = t^2) :
    p*a*(t*w*sinh z - a*cosh w) + q*b*(t*y*sinh z - b*cosh y)
    ≤ t*(t*z*sinh z - t*cosh z) := by
  linear_combination p * duration a t z w + q * duration b t z y
    + (z*sinh z / 2 - cosh z) * hm + (t^2*z*sinh z / 2) * hs

/-- Three durations on an edge. The middle duration is a quadratic mean. -/
theorem pair_compare {t a b p q k h v u K H V U : ℝ}
    (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hu : 0 < u)
    (hK : 0 < K) (hH : 0 < H) (hV : 0 < V) (hU : 0 < U)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1) (hm : p*a^2 + q*b^2 = t^2) :
    p*a*pair t a k h v K H V + q*b*pair t b k h u K H U ≤ t*pair t t k h h K H H := by
  rw [pair_formula t a hk hh hv hK hH hV, pair_formula t b hk hh hu hK hH hU,
    pair_formula t t hk hh hh hK hH hH]
  have m := combine t a b p q (angle K H H - angle k h h) (angle K H V - angle k h v)
    (angle K H U - angle k h u) hp hq hs hm
  linear_combination (2 * exp ((log k + log h + log K + log H) / 2)) * m

/-- A diagonal entry contributes equality, even if it is negative. -/
theorem pair_diag {t a b p q k h v u : ℝ}
    (hh : 0 < h) (hv : 0 < v) (hu : 0 < u) (hm : p*a^2 + q*b^2 = t^2) :
    p*a*pair t a k h v k h v + q*b*pair t b k h u k h u = t*pair t t k h h k h h := by
  unfold pair edge
  rw [div_self hh.ne', div_self hv.ne', div_self hu.ne']
  linear_combination -2 * k * h * hm

end MeasuredHeat
