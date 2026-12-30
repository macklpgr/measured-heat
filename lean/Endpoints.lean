import Flow

/-! Conservation of mass and the endpoint entropy estimates. -/

open Real Set Finset

namespace MeasuredHeat

noncomputable section

variable {ι : Type*} [Fintype ι] {A : ι → ι → ℝ} {t : ℝ}

def mass (k h : ι → ℝ) := ∑ i, k i * h i

theorem mass_pos [Nonempty ι] {k h : ι → ℝ}
    (hk : ∀ i, 0 < k i) (hh : ∀ i, 0 < h i) : 0 < mass k h :=
  sum_pos (fun i _ => mul_pos (hk i) (hh i)) univ_nonempty

theorem adjoint (hsym : ∀ i j, A i j = A j i) (k h : ι → ℝ) :
    mass (act A k) h = mass k (act A h) := by
  simp only [mass, act, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hsym j i]
  ring

theorem mass_balance (hsym : ∀ i j, A i j = A j i)
    {k h : ℝ → ι → ℝ} (hk : Flow A t k) (hh : Flow A (-t) h) :
    mass (k 1) (h 1) = mass (k 0) (h 0) := by
  have dh : ∀ r ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s => mass (k s) (h s)) 0 r := by
    intro r hr
    have dd := HasDerivAt.fun_sum (u := univ) (A := fun i s => k s i * h s i)
      (A' := fun i => t * act A (k r) i * h r i + k r i * (-t * act A (h r) i))
      (fun i _ => (hk r hr i).2.fun_mul (hh r hr i).2)
    have hz : ∑ i, (t * act A (k r) i * h r i + k r i * (-t * act A (h r) i)) = 0 := by
      calc
        _ = t * mass (act A (k r)) (h r) - t * mass (k r) (act A (h r)) := by
          simp only [mass, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [adjoint hsym, sub_self]
    rw [hz] at dd
    exact dd
  exact le_antisymm (dec zero_le_one (d := fun _ => 0) dh (fun _ _ => le_rfl))
    (inc zero_le_one (d := fun _ => 0) dh (fun _ _ => le_rfl))

private theorem weighting {k h v u w : ℝ} (hk : 0 < k) (hh : 0 < h)
    (hv : 0 < v) (hu : 0 < u) (hw : 0 < w) :
    k*h*angle k h v - k*h*angle k h h - k*h*(log w-log u) ≤
      u/w * (k*v) - k*h := by
  have l := Real.log_le_sub_one_of_pos (div_pos (mul_pos hv hu) (mul_pos hh hw))
  rw [Real.log_div (mul_pos hv hu).ne' (mul_pos hh hw).ne',
      Real.log_mul hv.ne' hu.ne', Real.log_mul hh.ne' hw.ne'] at l
  have m := mul_le_mul_of_nonneg_left l (mul_pos hk hh).le
  have he : k*h*(v*u/(h*w) - 1) = u/w * (k*v) - k*h := by
    field_simp
  rw [he] at m
  unfold angle
  linarith

/-- Weighted log-sum inequality. -/
theorem endpoint [Nonempty ι] {k h v : ι → ℝ}
    (hk : ∀ i, 0 < k i) (hh : ∀ i, 0 < h i) (hv : ∀ i, 0 < v i) :
    potential k h v - potential k h h ≤ mass k h * (log (mass k v) - log (mass k h)) := by
  have hu := mass_pos hk hh
  have hw := mass_pos hk hv
  have hsum := sum_le_sum (s := univ) (fun i _ => weighting (hk i) (hh i) (hv i) hu hw)
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, sum_sub_distrib, ← mul_sum] at hsum
  change potential k h v - potential k h h - mass k h * (log (mass k v) - log (mass k h))
    ≤ mass k h / mass k v * mass k v - mass k h at hsum
  rw [div_mul_cancel₀ _ hw.ne', sub_self] at hsum
  exact sub_nonpos.mp hsum

private theorem reverse (k h : ι → ℝ) : potential k h k = -potential k h h := by
  unfold potential angle
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem swapped (k h : ι → ℝ) : potential h k h = potential k h h := by
  unfold potential angle
  exact sum_congr rfl fun i _ => by ring

theorem start_bound [Nonempty ι] {k h : ι → ℝ}
    (hk : ∀ i, 0 < k i) (hh : ∀ i, 0 < h i) (hu : mass k k = 1) :
    mass k h * log (mass k h) ≤ 2 * potential k h h := by
  have aux := endpoint hk hh hk
  rw [hu, Real.log_one, reverse] at aux
  linarith

theorem end_bound [Nonempty ι] {k h : ι → ℝ}
    (hk : ∀ i, 0 < k i) (hh : ∀ i, 0 < h i) (hu : mass h h = 1) :
    2 * potential k h h ≤ -(mass k h * log (mass k h)) := by
  have aux := start_bound hh hk hu
  have hn := reverse h k
  rw [swapped] at hn
  rw [
      show mass h k = mass k h from sum_congr rfl fun i _ => mul_comm _ _] at aux
  linarith

end
end MeasuredHeat
