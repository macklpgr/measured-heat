import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
The supporting inequality for two directed currents. The proof uses
the convexity of x ↦ cosh √x on the positive half-line.
-/

open Real Set

namespace MeasuredHeat

theorem inc {f d : ℝ → ℝ} {x y : ℝ} (h : x ≤ y)
    (hd : ∀ r ∈ Icc x y, HasDerivAt f (d r) r)
    (hs : ∀ r ∈ Icc x y, 0 ≤ d r) : f x ≤ f y := by
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
    (f := f) (f' := d)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt)
    (fun r hr => hs r (interior_subset hr))
  exact m (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

theorem dec {f d : ℝ → ℝ} {x y : ℝ} (h : x ≤ y)
    (hd : ∀ r ∈ Icc x y, HasDerivAt f (d r) r)
    (hs : ∀ r ∈ Icc x y, d r ≤ 0) : f y ≤ f x := by
  have m := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x y)
    (f := f) (f' := d)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt)
    (fun r hr => hs r (interior_subset hr))
  exact m (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

private theorem d_sinh (x : ℝ) : HasDerivAt sinh (cosh x) x := by
  have hh := ((Real.hasDerivAt_exp x).fun_sub ((hasDerivAt_id' x).neg.exp)).div_const 2
  simpa only [show sinh = fun x => (exp x - exp (-x))/2 from funext Real.sinh_eq,
    Real.cosh_eq, Pi.neg_apply, mul_neg, mul_one, sub_neg_eq_add] using! hh

private theorem d_cosh (x : ℝ) : HasDerivAt cosh (sinh x) x := by
  have hh := ((Real.hasDerivAt_exp x).fun_add ((hasDerivAt_id' x).neg.exp)).div_const 2
  simpa only [show cosh = fun x => (exp x + exp (-x))/2 from funext Real.cosh_eq,
    Real.sinh_eq, Pi.neg_apply, mul_neg, mul_one, ← sub_eq_add_neg] using! hh

private theorem sinh_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sinh x := by
  rw [Real.sinh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)

/-- The jump sign in the variational argument, with the positive
denominator cleared. -/
theorem jump_sign (x : ℝ) : sinh x * (sinh x - x * cosh x) ≤ 0 := by
  have aux (y : ℝ) (hy : 0 ≤ y) : sinh y * (sinh y - y * cosh y) ≤ 0 := by
    have m := inc hy (f := fun z => z * cosh z - sinh z)
      (d := fun z => z * sinh z)
      (fun z _ => by
        convert ((hasDerivAt_id' z).fun_mul (d_cosh z)).fun_sub (d_sinh z) using 1
        ring)
      (fun z hz => mul_nonneg hz.1 (sinh_nn hz.1))
    simp only [zero_mul, Real.sinh_zero, sub_zero] at m
    exact mul_nonpos_of_nonneg_of_nonpos (sinh_nn hy) (by linarith)
  rcases le_total 0 x with hx | hx
  · exact aux x hx
  · have h := aux (-x) (neg_nonneg.mpr hx)
    rw [Real.sinh_neg,Real.cosh_neg] at h
    linarith

private theorem ratio {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    sinh x / x ≤ sinh y / y := by
  apply inc h (f := fun z => sinh z / z)
    (d := fun z => (cosh z * z - sinh z * 1) / z ^ 2)
  · intro z hz
    exact (d_sinh z).div (hasDerivAt_id' z) (hx.trans_le hz.1).ne'
  · intro z hz
    apply div_nonneg _ (sq_nonneg _)
    have hz' : 0 < z := hx.trans_le hz.1
    have hp : 0 < sinh z := by
      rw [Real.sinh_eq]
      exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)
    have hs := nonpos_of_mul_nonpos_right (jump_sign z) hp
    linarith

private theorem tangent {z w : ℝ} (hz : 0 < z) (hw : 0 ≤ w) :
    (w^2 - z^2) * (sinh z / z) ≤ 2 * (cosh w - cosh z) := by
  let f := fun r : ℝ => 2 * cosh r - r^2 * (sinh z / z)
  let d := fun r : ℝ => 2 * sinh r - 2 * r * (sinh z / z)
  have hd (r : ℝ) : HasDerivAt f (d r) r := by
    unfold f d
    convert ((d_cosh r).const_mul 2).fun_sub
      (((hasDerivAt_id' r).pow 2).mul_const (sinh z / z)) using 1
    ring
  have m : f z ≤ f w := by
    rcases le_total z w with h|h
    · refine inc h (d := d) (fun r _ => hd r) ?_
      intro r hr
      have hp := hz.trans_le hr.1
      have h' := (le_div_iff₀ hp).mp (ratio hz hr.1)
      unfold d
      linarith
    · refine dec h (d := d) (fun r _ => hd r) ?_
      intro r hr
      rcases (hw.trans hr.1).eq_or_lt with h0|hp
      · simp [d, ← h0]
      have h' := (div_le_iff₀ hp).mp (ratio hp hr.2)
      unfold d
      linarith
  unfold f at m
  linarith

/-- Scalar duration comparison. Equality holds at w = z, a = t. -/
theorem duration (a t z w : ℝ) :
    (a*t*w - (a^2+t^2)*z/2) * sinh z ≤ a^2 * (cosh w - cosh z) := by
  have aux (z w : ℝ) (hz : 0 < z) :
      (a*t*w - (a^2+t^2)*z/2) * sinh z ≤ a^2 * (cosh w - cosh z) := by
    have h := tangent hz (abs_nonneg w)
    rw [sq_abs, Real.cosh_abs] at h
    have hh := mul_le_mul_of_nonneg_left h (sq_nonneg a)
    have hs := mul_nonneg (sq_nonneg (a*w-t*z)) (div_nonneg (sinh_nn hz.le) hz.le)
    have hz' : z * (sinh z / z) = sinh z := by field_simp
    linear_combination hh / 2 + hs / 2 - (a*t*w-(a^2+t^2)*z/2) * hz'
  rcases lt_trichotomy z 0 with hn | he | hp
  · have h := aux (-z) (-w) (neg_pos.mpr hn)
    rw [Real.sinh_neg, Real.cosh_neg, Real.cosh_neg] at h
    linarith
  · rw [he, Real.sinh_zero, Real.cosh_zero, mul_zero]
    apply mul_nonneg (sq_nonneg _)
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp w, Real.add_one_le_exp (-w)]
  · exact aux z w hp

end MeasuredHeat
