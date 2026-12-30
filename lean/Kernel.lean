import Three
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! A finite real matrix represented by its continuous linear operator. -/

open Set Finset NormedSpace

namespace MeasuredHeat

noncomputable section

variable {ι : Type*} [Fintype ι] {A : ι → ι → ℝ}

abbrev Op (ι : Type*) [Fintype ι] := (ι → ℝ) →L[ℝ] (ι → ℝ)

/-- Multiplication by a finite matrix, acting on column vectors. -/
def gen (A : ι → ι → ℝ) : Op ι where
  toFun := act A
  map_add' := by intro x y; ext i; simp [act, mul_add, sum_add_distrib]
  map_smul' := by
    intro c x
    ext i
    simp only [act, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  cont := by
    unfold act
    fun_prop

/-- Heat at time t under a matrix A, starting at f. -/
def run (A : ι → ι → ℝ) (f : ι → ℝ) (t : ℝ) := (exp (t • gen A)) f

/-- Measurement against f of the heat started at g. -/
def measure (A : ι → ι → ℝ) (f g : ι → ℝ) (t : ℝ) := mass f (run A g t)

@[simp] theorem run_zero (A : ι → ι → ℝ) (f : ι → ℝ) : run A f 0 = f := by
  unfold run
  rw [zero_smul, exp_zero]
  rfl

def entry (f : ι → ℝ) (i : ι) : Op ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ (ι → ℝ) f)

theorem run_deriv (A : ι → ι → ℝ) (f : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => run A f s i) (act A (run A f t) i) t := by
  exact (entry f i).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (gen A) t)

theorem measure_deriv (A : ι → ι → ℝ) (f g : ι → ℝ) (t : ℝ) :
    HasDerivAt (measure A f g) (mass f (act A (run A g t))) t :=
  HasDerivAt.fun_sum (A := fun i s => f i * run A g s i)
    (fun i _ => (run_deriv A g t i).const_mul (f i))

private theorem shift_formula (M : Op ι) (c t : ℝ) :
    exp (t • (M+c • (1:Op ι))) = Real.exp (t*c) • exp (t • M) := by
  rw [smul_add, smul_smul, exp_add_of_commute_of_mem_ball (𝕂 := ℝ) ((Commute.one_right (t • M)).smul_right _) ((expSeries_radius_eq_top ℝ (Op ι)).symm ▸ edist_lt_top _ _) ((expSeries_radius_eq_top ℝ (Op ι)).symm ▸ edist_lt_top _ _),
    ← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, Real.exp_eq_exp_ℝ]

private theorem expansion (M : Op ι) (f : ι → ℝ) (t : ℝ) (i : ι) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (t^n * ((M^n) f i))) ((exp (t • M)) f i) := by
  have hh := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • M)).map
    (entry f i) (entry f i).continuous
  simp only [Function.comp_def, smul_pow, map_smul, smul_eq_mul] at hh
  exact hh

private def offset (A : ι → ι → ℝ) := ∑ i, |A i i|
private def shifted (A : ι → ι → ℝ) := gen A + offset A • (1 : Op ι)

private theorem positive_powers (hn : ∀ i j, i ≠ j → 0 ≤ A i j)
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (n : ℕ) (i : ι) :
    0 ≤ (shifted A ^ n) f i := by
  classical
  induction n generalizing i with
  | zero => rw [pow_zero]; exact hf i
  | succ n ih =>
    rw [pow_succ']
    let v := (shifted A ^ n) f
    change 0 ≤ (∑ j, A i j * v j) + offset A * v i
    have ho : -A i i ≤ offset A :=
      (neg_le_abs _).trans (single_le_sum (f := fun j => |A j j|)
        (fun j _ => abs_nonneg _) (mem_univ i))
    have nd : 0 ≤ A i i * v i + offset A * v i := by
      rw [← add_mul]
      exact mul_nonneg (by linarith) (ih i)
    rw [← add_sum_erase _ _ (mem_univ i),add_right_comm]
    exact add_nonneg nd (sum_nonneg fun j hj =>
      mul_nonneg (hn i j (mem_erase.mp hj).1.symm) (ih j))

private theorem series (A : ι → ι → ℝ) (f : ι → ℝ) (t : ℝ) (i : ι) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (t^n * ((shifted A ^ n) f i)))
      (Real.exp (t * offset A) * run A f t i) := by
  have h := expansion (shifted A) f t i
  unfold shifted at h
  rw [shift_formula] at h
  exact h

private theorem term_le (hn : ∀ i j, i ≠ j → 0 ≤ A i j)
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {t : ℝ} (ht : 0 ≤ t) (i : ι) (n : ℕ) :
    (n.factorial : ℝ)⁻¹ * (t^n * ((shifted A ^ n) f i)) ≤
      Real.exp (t * offset A) * run A f t i := by
  have h := series A f t i
  rw [← h.tsum_eq]
  exact h.summable.le_tsum n fun m _ => mul_nonneg (by positivity)
    (mul_nonneg (pow_nonneg ht _) (positive_powers hn hf m i))

theorem run_nonneg (hn : ∀ i j, i ≠ j → 0 ≤ A i j)
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    0 ≤ run A f t i := by
  have h := term_le hn hf ht i 0
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul] at h
  exact nonneg_of_mul_nonneg_right ((hf i).trans h) (Real.exp_pos _)

theorem isHeat (hn : ∀ i j, i ≠ j → 0 ≤ A i j)
    {f : ι → ℝ} (hf : ∀ i, 0 < f i) : Heat A (run A f) := by
  intro t ht i
  have h := term_le hn (fun j => (hf j).le) ht i 0
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul] at h
  exact ⟨pos_of_mul_pos_right ((hf i).trans_le h) (Real.exp_pos _).le, run_deriv _ _ _ _⟩

theorem run_support (hn : ∀ i j, i ≠ j → 0 ≤ A i j)
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {s t : ℝ} (ht : 0 < t) (i : ι)
    (hi : 0 < run A f s i) : 0 < run A f t i := by
  have ex : ∃ n : ℕ, 0 < (shifted A^n) f i := by
    by_contra! h
    have h0 (n : ℕ) := le_antisymm (h n) (positive_powers hn hf n i)
    have h' := (series A f s i).tsum_eq
    simp only [h0, mul_zero, tsum_zero] at h'
    exact (mul_pos (Real.exp_pos _) hi).ne h'
  obtain ⟨n, h⟩ := ex
  have hp : 0 < (n.factorial : ℝ)⁻¹ * (t^n * ((shifted A ^ n) f i)) := by
    have hf' := Nat.factorial_pos n
    positivity
  exact pos_of_mul_pos_right (hp.trans_le (term_le hn hf ht.le i n)) (Real.exp_pos _).le

theorem measure_support (hn : ∀ i j, i ≠ j → 0 ≤ A i j)
    {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    {s : ℝ} (hs : 0 < s) (hm : 0 < measure A f g s)
    (t : ℝ) (ht : 0 < t) : 0 < measure A f g t := by
  have ex : ∃ i, 0 < f i * run A g s i := by
    by_contra! h
    exact hm.not_ge (sum_nonpos fun i _ => h i)
  obtain ⟨i, hi⟩ := ex
  have hh := run_support hn hg ht i (pos_of_mul_pos_right hi (hf i))
  have hfi := pos_of_mul_pos_left hi (run_nonneg hn hg hs.le i)
  exact (mul_pos hfi hh).trans_le
    (single_le_sum (f := fun j => f j * run A g t j)
      (fun j _ => mul_nonneg (hf j) (run_nonneg hn hg ht.le j)) (mem_univ i))

end
end MeasuredHeat
