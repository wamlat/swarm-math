import Subthree.FiniteExtreme

/-! Approximate any admissible spectrum by finite variance measures.
Move the omitted mass to scale zero so the prescribed variance is
unchanged even when it lies at a boundary. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal


def Converges (r : Range) (a : ℕ → Action) (b : Action) : Prop :=
  ∀ f, ContinuousOn f (Icc 0 r.C) → Tendsto (fun i => a i f) atTop (𝓝 (b f))

variable {ν : Measure ℝ} (d : Spectrum ν) {r : Range}

def Valid (r : Range) (d : Spectrum ν) : Prop :=
  V ν ∈ Icc r.L r.W ∧ ∀ i, d.c i ≤ r.C

def amount (k : ℕ) := (d.c k)^2/2

def spectral : Action := fun f => d.g * f 0 + ∑' k, amount d k * f (d.c k)

def leftover (n : ℕ) := V ν - ∑ i ∈ Finset.range n, amount d i

def truncate (n : ℕ) : ArrayV (n+1) :=
  (Fin.cons (leftover d n) (fun k : Fin n => amount d k),
    Fin.cons 0 (fun k : Fin n => d.c k))

lemma masses : HasSum (amount d) (V ν - d.g) := d.total

lemma amount_nn (k : ℕ) : 0 ≤ amount d k := by unfold amount; positivity

lemma leftover_nn (n : ℕ) : 0 ≤ leftover d n := by
  have h := (masses d).summable.sum_le_tsum (Finset.range n) (fun k _ => amount_nn d k)
  rw [(masses d).tsum_eq] at h
  exact sub_nonneg.mpr (h.trans (sub_le_self _ d.hg))

lemma mass_truncate (n : ℕ) : mass (truncate d n) = V ν := by
  simp only [mass,truncate,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Fin.sum_univ_eq_sum_range,leftover,sub_add_cancel]

lemma trunc_allowed (h : Valid r d) (n : ℕ) : truncate d n ∈ allowed r (n+1) := by
  refine ⟨?_,?_,by rw [mass_truncate]; exact h.1⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact leftover_nn d n
    | succ k => simpa only [truncate,Fin.cons_succ] using amount_nn d k
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨le_rfl,r.cap⟩
  | succ k =>
    simp only [truncate,Fin.cons_succ]
    exact ⟨d.hc _,h.2 _⟩

lemma spectral_sum (h : Valid r d) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 r.C)) :
    Summable (fun i => amount d i * f (d.c i)) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply Summable.of_norm_bounded ((masses d).summable.mul_right B)
  intro i
  rw [norm_mul,Real.norm_of_nonneg (amount_nn _ _)]
  exact mul_le_mul_of_nonneg_left (hB _ ⟨d.hc _,h.2 _⟩) (amount_nn _ _)

theorem approximation (h : Valid r d) :
    Converges r (fun n => act (truncate d n)) (spectral d) := by
  intro f hf
  have h₀ : Tendsto (leftover d) atTop (𝓝 d.g) := by
    unfold leftover
    simpa only [sub_sub_cancel] using
      (tendsto_const_nhds (x := V ν)).sub (masses d).tendsto_sum_nat
  have e (n : ℕ) : act (truncate d n) f =
      leftover d n * f 0 + ∑ i ∈ Finset.range n, amount d i * f (d.c i) := by
    simp only [act,truncate,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [Fin.sum_univ_eq_sum_range (fun i => amount d i * f (d.c i))]
  simp only [e]
  exact (h₀.mul_const _).add (spectral_sum d h hf).hasSum.tendsto_sum_nat

end Subthree.Marginal.Extreme
