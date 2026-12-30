import Kernel

/-! Passage from positive vectors to arbitrary nonnegative unit vectors. -/
open Real Set Finset Filter Topology

namespace MeasuredHeat

noncomputable section

variable {ι : Type*} [Fintype ι] {A : ι → ι → ℝ} {f g : ι → ℝ}

def cost (A : ι → ι → ℝ) (f g : ι → ℝ) (x : ℝ) :=
  -(√x * log (measure A f g (√x)))

private theorem positive_concave [Nonempty ι] (hsym : ∀ i j, A i j = A j i)
    (hn : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i)
    (fu : mass f f = 1) (gu : mass g g = 1) :
    ConcaveOn ℝ (Ioi (0:ℝ)) (cost A f g) := by
  have h := heat_concave hsym hn (isHeat hn hf) (isHeat hn hg)
    (by simpa using fu) (by simpa using gu)
  rw [run_zero] at h
  exact h

private def approx (f : ι → ℝ) (z : ℝ) (i : ι) :=
  (f i + z) / √(∑ j, (f j + z)^2)

private theorem approx_prop [Nonempty ι] (hf : ∀ i, 0 ≤ f i) {z : ℝ} (hz : 0 < z) :
    (∀ i, 0 < approx f z i) ∧ mass (approx f z) (approx f z) = 1 := by
  have h : 0 < ∑ j, (f j + z)^2 := sum_pos
    (fun j _ => pow_pos (add_pos_of_nonneg_of_pos (hf j) hz) 2) univ_nonempty
  refine ⟨fun i => div_pos (add_pos_of_nonneg_of_pos (hf i) hz) (Real.sqrt_pos.mpr h), ?_⟩
  unfold mass approx
  simp only [← sq, div_pow, Real.sq_sqrt h.le]
  simp only [div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ h.ne'

private theorem approx_lim (fu : mass f f = 1) :
    Tendsto (approx f) (𝓝[>] 0) (𝓝 f) := by
  have h : Tendsto (fun z : ℝ => ∑ j, (f j + z)^2) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun z : ℝ => ∑ j, (f j + z)^2) := by fun_prop
    have he : ∑ j, (f j)^2 = 1 := by simpa only [sq, mass] using fu
    simpa [he] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hz : Tendsto (fun z : ℝ => f i + z) (𝓝[>] 0) (𝓝 (f i)) := by
    have hc : Continuous (fun z : ℝ => f i + z) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa only [Real.sqrt_one, div_one] using! hz.div h.sqrt (by simp)

private theorem cost_lim (fu : mass f f = 1) (gu : mass g g = 1)
    {x : ℝ} (hp : 0 < measure A f g (√x)) :
    Tendsto (fun z => cost A (approx f z) (approx g z) x) (𝓝[>] 0) (𝓝 (cost A f g x)) := by
  have ht := (NormedSpace.exp ((√x) • gen A)).continuous.tendsto g
  have hm : Tendsto (fun z => measure A (approx f z) (approx g z) (√x))
      (𝓝[>] 0) (𝓝 (measure A f g (√x))) := by
    unfold measure mass
    refine tendsto_finsetSum (f := fun i z => approx f z i * run A (approx g z) (√x) i)
      univ fun i _ => ?_
    exact (tendsto_pi_nhds.mp (approx_lim fu) i).mul
      (tendsto_pi_nhds.mp (ht.comp (approx_lim gu)) i)
  exact ((hm.log hp.ne').const_mul _).neg

/-- The finite measured heat concavity theorem. Here A is an arbitrary symmetric
real matrix with nonnegative off-diagonal entries. The spectral condition is
unnecessary for this part. -/
theorem finite_concave [Nonempty ι] (hsym : ∀ i j, A i j = A j i)
    (hn : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (fu : mass f f = 1) (gu : mass g g = 1)
    {s : ℝ} (hs : 0 < s) (hm : 0 < measure A f g s) :
    ConcaveOn ℝ (Ioi (0:ℝ)) (cost A f g) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy p q hp hq hpq
  have hlim (z : ℝ) (hz : z ∈ Ioi (0:ℝ)) := cost_lim fu gu (x := z)
    (measure_support hn hf hg hs hm _ (Real.sqrt_pos.mpr hz))
  have hz := (convex_Ioi (0:ℝ) (𝕜 := ℝ)) hx hy hp hq hpq
  refine le_of_tendsto_of_tendsto (((hlim x hx).const_mul p).add ((hlim y hy).const_mul q))
    (hlim _ hz) ?_
  filter_upwards [eventually_mem_nhdsWithin] with z hz'
  obtain ⟨hf', fu'⟩ := approx_prop hf hz'
  obtain ⟨hg', gu'⟩ := approx_prop hg hz'
  exact (positive_concave hsym hn hf' hg' fu' gu').2 hx hy hp hq hpq

end
end MeasuredHeat
