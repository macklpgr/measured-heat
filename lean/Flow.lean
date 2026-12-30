import Pair

/-!
Entropy comparison for three durations of a common linear system.
Only the two reference flows and two competing backward flows are needed.
-/

open Real Set Finset

namespace MeasuredHeat

noncomputable section

variable {ι : Type*} [Fintype ι]

def act (A : ι → ι → ℝ) (x : ι → ℝ) (i : ι) := ∑ j, A i j * x j
def potential (k h v : ι → ℝ) := ∑ i, k i * h i * angle (k i) (h i) (v i)
def changeRate (A : ι → ι → ℝ) (t a : ℝ) (k h v : ι → ℝ) :=
  ∑ i, ∑ j, A i j * edge t a (k i) (h i) (v i) (k j) (h j) (v j)

def Flow (A : ι → ι → ℝ) (t : ℝ) (k : ℝ → ι → ℝ) : Prop :=
  ∀ r ∈ Icc (0:ℝ) 1, ∀ i, 0 < k r i ∧
    HasDerivAt (fun s => k s i) (t * act A (k r) i) r

variable {A : ι → ι → ℝ} {t a b p q : ℝ}

private theorem rate_identity (k h v : ι → ℝ) (i : ι) (hk : 0 < k i)
    (hh : 0 < h i) (hv : 0 < v i) :
    (t * act A k i * h i + k i * (-t * act A h i)) * angle (k i) (h i) (v i) +
    k i * h i * ((-a * act A v i) / v i -
      (t * act A k i / k i + (-t * act A h i) / h i) / 2) =
    ∑ j, A i j * edge t a (k i) (h i) (v i) (k j) (h j) (v j) := by
  simp only [act, mul_sum, sum_mul, div_eq_mul_inv, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold edge
  field_simp
  ring

theorem potential_deriv {k h v : ℝ → ι → ℝ} (hk : Flow A t k)
    (hh : Flow A (-t) h) (hv : Flow A (-a) v) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => potential (k s) (h s) (v s))
      (changeRate A t a (k r) (h r) (v r)) r := by
  unfold potential changeRate
  refine HasDerivAt.fun_sum (A := fun i s => k s i * h s i * angle (k s i) (h s i) (v s i)) ?_
  intro i _
  obtain ⟨hk', dk⟩ := hk r hr i
  obtain ⟨hh', dh⟩ := hh r hr i
  obtain ⟨hv', dv⟩ := hv r hr i
  rw [← rate_identity (k r) (h r) (v r) i hk' hh' hv']
  exact (dk.fun_mul dh).fun_mul ((dv.log hv'.ne').fun_sub
    (((dk.log hk'.ne').fun_add (dh.log hh'.ne')).div_const 2))

private theorem symmetrize (hsym : ∀ i j, A i j = A j i) (k h v : ι → ℝ) :
    2 * changeRate A t a k h v =
      ∑ i, ∑ j, A i j * pair t a (k i) (h i) (v i) (k j) (h j) (v j) := by
  simp only [pair, mul_add, sum_add_distrib, two_mul, changeRate]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hsym]

theorem rate_compare (hsym : ∀ i j, A i j = A j i)
    (hn : ∀ i j, i ≠ j → 0 ≤ A i j) {k h v u : ι → ℝ}
    (hk : ∀ i, 0 < k i) (hh : ∀ i, 0 < h i)
    (hv : ∀ i, 0 < v i) (hu : ∀ i, 0 < u i)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1) (hm : p*a^2 + q*b^2 = t^2) :
    p*a * changeRate A t a k h v + q*b * changeRate A t b k h u
      ≤ t * changeRate A t t k h h := by
  suffices p*a * (2 * changeRate A t a k h v) + q*b * (2 * changeRate A t b k h u)
      ≤ t * (2 * changeRate A t t k h h) by linarith
  rw [symmetrize hsym, symmetrize hsym, symmetrize hsym]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_left_comm (p*a) (A i j),mul_left_comm (q*b) (A i j),
    mul_left_comm t (A i j),← mul_add]
  by_cases hij : i = j
  · subst j
    exact le_of_eq (congrArg (A i i * ·) (pair_diag (hh i) (hv i) (hu i) hm))
  exact mul_le_mul_of_nonneg_left
    (pair_compare (hk i) (hh i) (hv i) (hu i) (hk j) (hh j) (hv j) (hu j) hp hq hs hm)
    (hn i j hij)

/-- The weighted gap between the three potentials decreases along the flows. -/
theorem compare_flow (hsym : ∀ i j, A i j = A j i)
    (hn : ∀ i j, i ≠ j → 0 ≤ A i j) {k h v u : ℝ → ι → ℝ}
    (hk : Flow A t k) (hh : Flow A (-t) h) (hv : Flow A (-a) v) (hu : Flow A (-b) u)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1) (hm : p*a^2 + q*b^2 = t^2) :
    p*a * potential (k 1) (h 1) (v 1) + q*b * potential (k 1) (h 1) (u 1)
      - t * potential (k 1) (h 1) (h 1) ≤
    p*a * potential (k 0) (h 0) (v 0) + q*b * potential (k 0) (h 0) (u 0)
      - t * potential (k 0) (h 0) (h 0) := by
  apply dec zero_le_one
    (f := fun s => p*a * potential (k s) (h s) (v s) + q*b * potential (k s) (h s) (u s)
      - t * potential (k s) (h s) (h s))
    (d := fun s => p*a * changeRate A t a (k s) (h s) (v s) +
      q*b * changeRate A t b (k s) (h s) (u s) - t * changeRate A t t (k s) (h s) (h s))
  · intro r hr
    exact (((potential_deriv hk hh hv r hr).const_mul (p*a)).fun_add
      ((potential_deriv hk hh hu r hr).const_mul (q*b))).fun_sub
      ((potential_deriv hk hh hh r hr).const_mul t)
  · intro r hr
    exact sub_nonpos.mpr (rate_compare hsym hn (fun i => (hk r hr i).1)
      (fun i => (hh r hr i).1) (fun i => (hv r hr i).1)
      (fun i => (hu r hr i).1) hp hq hs hm)

end
end MeasuredHeat
