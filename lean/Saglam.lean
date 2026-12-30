import Finite

/-!
Direct formulation of the finite-dimensional question in M. Sağlam,
*Near log-convexity of measured heat in (discrete) time and consequences*,
FOCS 2018, Conjecture VI.1.
-/

open Real Finset
namespace MeasuredHeat
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def generator (S : ι → ι → ℝ) (i j : ι) : ℝ := S i j - if i = j then 1 else 0

omit [DecidableEq ι] in
private theorem row_bound {S : ι → ι → ℝ}
    (hsym : ∀ i j, S i j = S j i) (hn : ∀ i j, 0 ≤ S i j)
    (hr : ∀ i, ∑ j, S i j ≤ 1) (v : ι → ℝ) :
    mass v (act S v) ≤ mass v v := by
  have h : 2 * mass v (act S v) ≤
      ∑ i, ∑ j, (S i j * (v i)^2 + S j i * (v j)^2) := by
    simp only [mass, act, mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [hsym j i]
    have hp := hn i j
    linear_combination (S i j) * sq_nonneg (v i - v j)
  have hu : ∑ i, ∑ j, S i j * (v i)^2 ≤ mass v v := by
    refine sum_le_sum fun i _ => ?_
    rw [← sum_mul, ← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (hr i)
  have he : ∑ i, ∑ j, S j i * (v j)^2 = ∑ i, ∑ j, S i j * (v i)^2 := sum_comm
  simp only [sum_add_distrib, he] at h
  linarith

theorem substochastic {S : ι → ι → ℝ} (hsym : ∀ i j, S i j = S j i)
    (hn : ∀ i j, 0 ≤ S i j) (hr : ∀ i, ∑ j, S i j ≤ 1) :
    Dissipative (generator S) := by
  intro v
  have he (i : ι) : act (generator S) v i = act S v i - v i := by
    simp [act, generator, sub_mul, sum_sub_distrib]
  simp only [mass, he, mul_sub, sum_sub_distrib]
  exact sub_nonpos.mpr (row_bound hsym hn hr v)

/-- The log inequality for u(t) = ⟨f, exp(t(S−I)) g⟩. -/
theorem saglam [Nonempty ι] {S : ι → ι → ℝ} {f g : ι → ℝ}
    (hsym : ∀ i j, S i j = S j i) (hn : ∀ i j, 0 ≤ S i j)
    (hr : ∀ i, ∑ j, S i j ≤ 1)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (fu : ∑ i, f i * f i = 1) (gu : ∑ i, g i * g i = 1)
    {t : ℝ} (ht : 0 < t) (hm : 0 < measure (generator S) f g t) :
    2 * log (measure (generator S) f g t) ≤
      t^2 * deriv (deriv (fun x => log (measure (generator S) f g x))) t := by
  apply log_inequality _ _ (substochastic hsym hn hr) hf hg fu gu ht hm
  · intro i j
    simp only [generator, hsym i j, eq_comm (a := i)]
  · intro i j hij
    simpa [generator, hij] using hn i j

end
end MeasuredHeat
