import Concavity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Recovering the first and second derivative estimates from concavity. -/
open Real Set

namespace MeasuredHeat
noncomputable section

private theorem tangent_bounds {F : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioi (0:ℝ)) F)
    (hn : ∀ x, 0 < x → 0 ≤ F x) {x d : ℝ} (hx : 0 < x) (hd : HasDerivAt F d x) :
    0 ≤ d ∧ x*d ≤ F x := by
  have major (y : ℝ) (hy : 0 < y) : 0 ≤ F x + d * (y-x) := by
    refine (hn y hy).trans ?_
    rcases lt_trichotomy x y with h|h|h
    · have hu := hc.slope_le_of_hasDerivAt hx hy h hd
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hu
      linarith
    · rw [h, sub_self, mul_zero, add_zero]
    · have hu := hc.le_slope_of_hasDerivAt hy hx h hd
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hu
      linarith
  constructor
  · by_contra! h
    have hpos := hn x hx
    have h' := major (x+(F x+1)/(-d)) (by
      exact add_pos hx (div_pos (by linarith) (by linarith)))
    rw [add_sub_cancel_left, div_neg, mul_neg, mul_div_cancel₀ _ h.ne] at h'
    linarith
  · by_contra! h
    have hd' := pos_of_mul_pos_right ((hn x hx).trans_lt h) hx.le
    have h' := major ((x*d-F x)/2/d)
      (div_pos (div_pos (sub_pos.mpr h) (by norm_num)) hd')
    rw [mul_sub, mul_div_cancel₀ _ hd'.ne'] at h'
    linarith

private def transform (s : ℝ → ℝ) (x : ℝ) := √x * s (√x)
private def grad (s : ℝ → ℝ) (t : ℝ) := (s t + t*deriv s t) / (2*t)

private theorem grad_eq {s : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hd : DifferentiableAt ℝ s t) :
    HasDerivAt (transform s) (grad s t) (t^2) := by
  have hp := Real.hasDerivAt_sqrt (pow_pos ht 2).ne'
  have hs : HasDerivAt s (deriv s t) (√(t^2)) := by
    rw [Real.sqrt_sq ht.le]; exact hd.hasDerivAt
  have h := hp.fun_mul (hs.comp (t^2) hp)
  unfold transform grad
  convert h using 1
  · rfl
  · simp only [Function.comp_apply, Real.sqrt_sq ht.le]
    ring

private theorem grad_decreases {s : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioi (0:ℝ)) (transform s))
    (hd : ∀ t, 0 < t → DifferentiableAt ℝ s t) :
    AntitoneOn (grad s) (Ioi (0:ℝ)) := by
  intro t ht u hu htu
  change 0 < t at ht
  change 0 < u at hu
  rcases htu.eq_or_lt with h|h
  · exact h ▸ le_refl _
  have hi : t^2 < u^2 := by nlinarith
  exact (hc.le_slope_of_hasDerivAt (pow_pos ht 2) (pow_pos hu 2) hi (grad_eq hu (hd u hu))).trans
    (hc.slope_le_of_hasDerivAt (pow_pos ht 2) (pow_pos hu 2) hi (grad_eq ht (hd t ht)))

private theorem grad_deriv {s : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hd : DifferentiableAt ℝ s t) (hd' : DifferentiableAt ℝ (deriv s) t) :
    HasDerivAt (grad s)
      ((t^2 * deriv (deriv s) t + t*deriv s t - s t) / (2*t^2)) t := by
  have h := (hd.hasDerivAt.fun_add ((hasDerivAt_id' t).fun_mul hd'.hasDerivAt)).div
    ((hasDerivAt_id' t).const_mul 2) (show 2*t ≠ 0 by positivity)
  convert h using 1
  · rfl
  · field_simp
    ring

/-- The two differential bounds, assuming only the scalar concavity and sign
conditions and twice differentiability at the times under consideration. -/
theorem differential {s : ℝ → ℝ}
    (hc : ConcaveOn ℝ (Ioi (0:ℝ)) (fun x => √x * s (√x)))
    (hn : ∀ x, 0 < x → 0 ≤ s x)
    (hd : ∀ x, 0 < x → DifferentiableAt ℝ s x)
    {t : ℝ} (ht : 0 < t) (hd' : DifferentiableAt ℝ (deriv s) t) :
    |t * deriv s t| ≤ s t ∧
    t^2 * deriv (deriv s) t ≤ s t - t * deriv s t ∧
    s t - t * deriv s t ≤ 2 * s t := by
  have hm := grad_decreases hc hd
  have hnd := hm.derivWithin_nonpos (x := t)
  rw [derivWithin_of_isOpen isOpen_Ioi ht, (grad_deriv ht (hd t ht) hd').deriv] at hnd
  have hn' := (div_le_iff₀ (show 0 < 2*t^2 by positivity)).mp hnd
  have htr (x : ℝ) (hx : 0 < x) : 0 ≤ transform s x :=
    mul_nonneg (Real.sqrt_nonneg _) (hn _ (Real.sqrt_pos.mpr hx))
  obtain ⟨l,u⟩ := tangent_bounds hc htr (pow_pos ht 2) (grad_eq ht (hd t ht))
  unfold grad at u
  unfold grad at l
  rw [Real.sqrt_sq ht.le] at u
  have ll := (le_div_iff₀ (show 0 < 2*t by positivity)).mp l
  have uu : t*deriv s t ≤ s t := by
    field_simp at u
    linarith
  exact ⟨abs_le.mpr ⟨by linarith, uu⟩, by linarith, by linarith⟩

end
end MeasuredHeat
