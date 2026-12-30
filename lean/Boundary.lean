import Saglam

/-! Regularity of log measurements and a form valid at the boundary. -/
open Real Set Finset Filter Topology

namespace MeasuredHeat
noncomputable section

variable {ι : Type*} [Fintype ι] {A : ι → ι → ℝ} {f g : ι → ℝ}

theorem measure_C2 (A : ι → ι → ℝ) (f g : ι → ℝ) (t : ℝ) :
    ContDiffAt ℝ 2 (measure A f g) t := by
  have ht : ContDiffAt ℝ 2 (fun x : ℝ => x • gen A) t :=
    contDiffAt_id.smul contDiffAt_const
  have hd := (NormedSpace.exp_analytic (𝕂 := ℝ) (t • gen A)).contDiffAt.comp t ht
  unfold measure mass
  refine ContDiffAt.sum (f := fun i x => f i * run A g x i) (s := univ) ?_
  intro i _
  exact contDiffAt_const.mul ((entry g i).contDiff.contDiffAt.comp t hd)

theorem log_C2 {t : ℝ} (hm : 0 < measure A f g t) :
    ContDiffAt ℝ 2 (fun x => log (measure A f g x)) t :=
  (measure_C2 A f g t).log hm.ne'

private theorem second_log {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u t) (hp : 0 < u t) :
    deriv (deriv (fun x => log (u x))) t =
      (deriv (deriv u) t * u t - deriv u t * deriv u t) / (u t)^2 := by
  have hd : ContDiffAt ℝ 1 (deriv u) t := hu.derivWithin (by norm_num)
  have h := (hd.differentiableAt (by norm_num)).hasDerivAt.div
    (hu.differentiableAt (by norm_num)).hasDerivAt hp.ne'
  suffices deriv (fun x => log (u x)) =ᶠ[𝓝 t] (deriv u) / u from
    (h.congr_of_eventuallyEq this).deriv
  filter_upwards [hu.eventually (by norm_num), hu.continuousAt.eventually
    (lt_mem_nhds hp)] with x hx hb
  exact deriv.log (hx.differentiableAt (by norm_num)) (ne_of_gt hb)

/-- No division by u. At zero measurement the convention is 0² log 0 = 0.
At time zero the left side is nonpositive by contraction. -/
theorem boundary_inequality [Nonempty ι] (hsym : ∀ i j, A i j = A j i)
    (hn : ∀ i j, i ≠ j → 0 ≤ A i j) (ha : Dissipative A)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (fu : mass f f = 1) (gu : mass g g = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    let u := measure A f g
    2 * (u t)^2 * log (u t) ≤
      t^2 * (u t * deriv (deriv u) t - (deriv u t)^2) := by
  let u := measure A f g
  have hp (x : ℝ) (hx : 0 ≤ x) : 0 ≤ u x :=
    sum_nonneg fun i _ => mul_nonneg (hf i) (run_nonneg hn hg hx i)
  change 2 * (u t)^2 * log (u t) ≤ t^2 * (u t * deriv (deriv u) t - (deriv u t)^2)
  rcases ht.eq_or_lt with hz|ht'
  · subst t
    rw [zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.log_nonpos (hp _ le_rfl) (measure_le_one ha fu gu le_rfl))
  rcases (hp t ht).eq_or_lt with hz|hpos
  · have dh : deriv u t = 0 := by
      have he : IsLocalMin u t := by
        filter_upwards [lt_mem_nhds ht'] with x hx
        rw [← hz]
        exact hp x (le_of_lt hx)
      exact he.deriv_eq_zero
    rw [← hz, dh]
    simp
  have h := log_inequality hsym hn ha hf hg fu gu ht' hpos
  rw [second_log (measure_C2 A f g t) hpos, ← mul_div_assoc] at h
  have hl := (le_div_iff₀ (pow_pos hpos 2)).mp h
  change 2 * log (u t) * (u t)^2 ≤
    t^2 * (deriv (deriv u) t * u t - deriv u t * deriv u t) at hl
  linarith

/-- Near log-convexity on the positive half-line, including regularity. -/
def NearlyLogConvex (u : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → 0 < u t ∧ u t ≤ 1) ∧
  ContDiffOn ℝ 2 (fun t => log (u t)) (Set.Ioi (0:ℝ)) ∧
  ∀ t : ℝ, 0 < t → 2 * log (u t) ≤ t^2 * deriv (deriv (fun x => log (u x))) t

/-- Either the positive-time measurement vanishes identically or it has
all the properties in the log statement of Conjecture VI.1. -/
theorem saglam_dichotomy [Nonempty ι] [DecidableEq ι] {S : ι → ι → ℝ}
    (hsym : ∀ i j, S i j = S j i) (hn : ∀ i j, 0 ≤ S i j)
    (hr : ∀ i, ∑ j, S i j ≤ 1)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (fu : ∑ i, f i * f i = 1) (gu : ∑ i, g i * g i = 1) :
    (∀ t : ℝ, 0 < t → measure (generator S) f g t = 0) ∨
      NearlyLogConvex (measure (generator S) f g) := by
  have hoff : ∀ i j, i ≠ j → 0 ≤ generator S i j := by
    intro i j hij
    simpa [generator, hij] using hn i j
  by_cases hx : ∃ t : ℝ, 0 < t ∧ 0 < measure (generator S) f g t
  · obtain ⟨t, ht, hp⟩ := hx
    have hm := measure_support hoff hf hg ht hp
    right
    refine ⟨fun x h => ⟨hm x h, measure_le_one (substochastic hsym hn hr) fu gu h.le⟩, ?_,
      fun x h => saglam hsym hn hr hf hg fu gu h (hm x h)⟩
    exact isOpen_Ioi.contDiffOn_iff.mpr fun x hx => log_C2 (hm x hx)
  · left
    intro t ht
    have h : 0 ≤ measure (generator S) f g t :=
      sum_nonneg fun i _ => mul_nonneg (hf i) (run_nonneg hoff hg ht.le i)
    exact le_antisymm (not_lt.mp fun hh => hx ⟨t,ht,hh⟩) h

end
end MeasuredHeat
