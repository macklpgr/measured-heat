import Endpoints

/-! Concavity for positive finite flows, expressed at any three durations. -/

open Real Set Finset

namespace MeasuredHeat

noncomputable section

private theorem mean_le {p q a b t : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1) (ht : 0 < t)
    (hm : p*a^2 + q*b^2 = t^2) : 0 ≤ t - p*a - q*b := by
  have aux : 0 ≤ 2*t*(t - p*a - q*b) := by
    linear_combination p * sq_nonneg (a-t) + q * sq_nonneg (b-t) + hm + t^2 * hs
  exact nonneg_of_mul_nonneg_right aux (by positivity)

variable {ι : Type*} [Fintype ι] [Nonempty ι] {A : ι → ι → ℝ}

/-- The core finite comparison. No spectral condition is needed. -/
theorem three {p q a b t : ℝ}
    (hsym : ∀ i j, A i j = A j i) (hn : ∀ i j, i ≠ j → 0 ≤ A i j)
    {k h v u : ℝ → ι → ℝ}
    (hk : Flow A t k) (hh : Flow A (-t) h) (hv : Flow A (-a) v) (hu : Flow A (-b) u)
    (funit : mass (k 0) (k 0) = 1) (gunit : mass (h 1) (h 1) = 1)
    (vg : v 1 = h 1) (ug : u 1 = h 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hm : p*a^2 + q*b^2 = t^2) :
    t * log (mass (k 0) (h 0)) ≤
      p*a * log (mass (k 0) (v 0)) + q*b * log (mass (k 0) (u 0)) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have k0 (i) := (hk 0 h0 i).1
  have g0 (i) := (hh 0 h0 i).1
  have first := start_bound k0 g0 funit
  have last := end_bound (fun i => (hk 1 h1 i).1) (fun i => (hh 1 h1 i).1) gunit
  rw [mass_balance hsym hk hh] at last
  have gap : potential (k 1) (h 1) (h 1) - potential (k 0) (h 0) (h 0) ≤
      -(mass (k 0) (h 0) * log (mass (k 0) (h 0))) := by linarith
  have cmp := compare_flow hsym hn hk hh hv hu hp hq hs hm
  rw [vg, ug] at cmp
  have va := endpoint k0 g0 (fun i => (hv 0 h0 i).1)
  have vb := endpoint k0 g0 (fun i => (hu 0 h0 i).1)
  have hgap := mean_le hp hq hs ht hm
  apply le_of_mul_le_mul_left _ (mass_pos k0 g0)
  linear_combination cmp + (p*a) * va + (q*b) * vb + (t-p*a-q*b) * gap

/-- A positive solution of the heat equation on the nonnegative half-line.
We use the derivative on the full line so endpoints can be handled directly. -/
def Heat (A : ι → ι → ℝ) (f : ℝ → ι → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ i, 0 < f t i ∧
    HasDerivAt (fun s => f s i) (act A (f t) i) t

omit [Nonempty ι] in
private theorem forward {f : ℝ → ι → ℝ} (hf : Heat A f) {t : ℝ} (ht : 0 < t) :
    Flow A t (fun r => f (t*r)) := by
  intro r hr i
  have hm := hf (t*r) (mul_nonneg ht.le hr.1) i
  refine ⟨hm.1, ?_⟩
  convert hm.2.comp r ((hasDerivAt_id' r).const_mul t) using 1
  · rfl
  ring

omit [Nonempty ι] in
private theorem backward {f : ℝ → ι → ℝ} (hf : Heat A f) {t : ℝ} (ht : 0 < t) :
    Flow A (-t) (fun r => f (t*(1-r))) := by
  intro r hr i
  have hm := hf (t*(1-r)) (mul_nonneg ht.le (sub_nonneg.mpr hr.2)) i
  refine ⟨hm.1, ?_⟩
  convert hm.2.comp r (((hasDerivAt_id' r).const_sub 1).const_mul t) using 1
  · rfl
  ring

/-- Concavity of the measured heat cost for positive solutions of a
finite symmetric linear system with nonnegative off-diagonal entries. -/
theorem heat_concave (hsym : ∀ i j, A i j = A j i) (hn : ∀ i j, i ≠ j → 0 ≤ A i j)
    {f g : ℝ → ι → ℝ} (hf : Heat A f) (hg : Heat A g)
    (funit : mass (f 0) (f 0) = 1) (gunit : mass (g 0) (g 0) = 1) :
    ConcaveOn ℝ (Ioi (0:ℝ)) (fun x => -(√x * log (mass (f 0) (g (√x))))) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy p q hp hq hs
  simp only [Set.mem_Ioi] at hx hy
  simp only [smul_eq_mul]
  have hz : 0 < p*x + q*y := by
    rcases hp.eq_or_lt with hz | hpos
    · rw [← hz, zero_mul, zero_add]
      have : q = 1 := by linarith
      rwa [this, one_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos hpos hx) (mul_nonneg hq hy.le)
  have ht := Real.sqrt_pos.2 hz
  have tx := Real.sqrt_pos.2 hx
  have ty := Real.sqrt_pos.2 hy
  have hm : p * (√x)^2 + q * (√y)^2 = (√(p*x + q*y))^2 := by
    rw [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, Real.sq_sqrt hz.le]
  have main := three hsym hn (forward hf ht) (backward hg ht)
    (backward hg tx) (backward hg ty) (by simpa using funit) (by simpa using gunit)
    (by simp) (by simp) hp hq hs tx ty ht hm
  simp only [mul_zero, sub_zero, mul_one] at main
  linarith

end
end MeasuredHeat
