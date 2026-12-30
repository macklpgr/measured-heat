import Differential

/-! The finite-dimensional bounds on the derivatives of the log measurement. -/
open Real Set Finset Filter Topology

namespace MeasuredHeat
noncomputable section

variable {ι : Type*} [Fintype ι] {A : ι → ι → ℝ} {f g : ι → ℝ}

/-- The nonpositive quadratic form condition for a symmetric generator. -/
def Dissipative (A : ι → ι → ℝ) : Prop := ∀ v : ι → ℝ, mass v (act A v) ≤ 0

theorem norm_decay (ha : Dissipative A) (g : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    mass (run A g t) (run A g t) ≤ mass g g := by
  have h := dec ht (f := fun x => mass (run A g x) (run A g x))
    (d := fun x => 2 * mass (run A g x) (act A (run A g x))) (by
      intro r _
      simp only [mass, mul_sum]
      refine HasDerivAt.fun_sum (A := fun i s => run A g s i * run A g s i) ?_
      intro i _
      have d := run_deriv A g r i
      convert d.fun_mul d using 1
      ring) (fun _ _ => mul_nonpos_of_nonneg_of_nonpos (by norm_num) (ha _))
  simpa only [run_zero] using h

theorem measure_le_one (ha : Dissipative A) (fu : mass f f = 1) (gu : mass g g = 1)
    {t : ℝ} (ht : 0 ≤ t) : measure A f g t ≤ 1 := by
  have hl (v : ι → ℝ) : 2 * mass f v ≤ mass f f + mass v v := by
    simp only [mass, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (f i - v i)]
  unfold measure
  linarith [norm_decay ha g ht, hl (run A g t)]

def loss (A : ι → ι → ℝ) (f g : ι → ℝ) (t : ℝ) := -log (measure A f g t)

theorem loss_deriv {t : ℝ} (hsym : ∀ i j, A i j = A j i)
    (hm : 0 < measure A f g t) :
    HasDerivAt (loss A f g) (-(measure A (act A f) g t / measure A f g t)) t := by
  have h := ((measure_deriv A f g t).log hm.ne').neg
  rw [← adjoint hsym] at h
  exact h

/-- Differentiability twice is proved explicitly, since Lean's total derivative
would otherwise be zero by convention at points where it does not exist. -/
theorem loss_smooth {t : ℝ} (hsym : ∀ i j, A i j = A j i)
    (hm : 0 < measure A f g t) :
    DifferentiableAt ℝ (loss A f g) t ∧ DifferentiableAt ℝ (deriv (loss A f g)) t := by
  refine ⟨(loss_deriv hsym hm).differentiableAt, ?_⟩
  have h := measure_deriv A f g t
  have hv := ((measure_deriv A (act A f) g t).differentiableAt.div
    h.differentiableAt hm.ne').neg
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds hm)] with x hx
  exact (loss_deriv hsym hx).deriv

/-- The differential inequalities in the finite heat theorem. -/
theorem finite_differential [Nonempty ι] (hsym : ∀ i j, A i j = A j i)
    (hn : ∀ i j, i ≠ j → 0 ≤ A i j) (ha : Dissipative A)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (fu : mass f f = 1) (gu : mass g g = 1)
    {t : ℝ} (ht : 0 < t) (hm : 0 < measure A f g t) :
    |t * deriv (loss A f g) t| ≤ loss A f g t ∧
    t^2 * deriv (deriv (loss A f g)) t ≤ loss A f g t - t * deriv (loss A f g) t ∧
    loss A f g t - t * deriv (loss A f g) t ≤ 2 * loss A f g t := by
  have hp := measure_support hn hf hg ht hm
  have hc : ConcaveOn ℝ (Ioi (0:ℝ)) (fun x => √x * loss A f g (√x)) := by
    simpa only [loss, mul_neg] using! finite_concave hsym hn hf hg fu gu ht hm
  exact differential hc
    (fun x hx => neg_nonneg.mpr (Real.log_nonpos (hp x hx).le (measure_le_one ha fu gu hx.le)))
    (fun x hx => (loss_smooth hsym (hp x hx)).1)
    ht (loss_smooth hsym hm).2

/-- Sağlam's logarithmic inequality for any symmetric dissipative generator
with nonnegative off-diagonal entries. -/
theorem log_inequality [Nonempty ι] (hsym : ∀ i j, A i j = A j i)
    (hn : ∀ i j, i ≠ j → 0 ≤ A i j) (ha : Dissipative A)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (fu : mass f f = 1) (gu : mass g g = 1)
    {t : ℝ} (ht : 0 < t) (hm : 0 < measure A f g t) :
    2 * log (measure A f g t) ≤
      t^2 * deriv (deriv (fun x => log (measure A f g x))) t := by
  have h := (finite_differential hsym hn ha hf hg fu gu ht hm).2
  have hl : loss A f g = -(fun x => log (measure A f g x)) := rfl
  have hd (z : ℝ → ℝ) : deriv (-z) = -deriv z := deriv.neg'
  rw [hl, hd, hd] at h
  simp only [Pi.neg_apply] at h
  linarith

end
end MeasuredHeat
