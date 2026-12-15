import Subthree.RowFrequencies

/-! Count every eigenvalue tied at the cutoff to dominate the tail in any decreasing order. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

variable {γ q K₁ : ℝ}
variable {δ B M : ℝ}

variable {d' b' a' C' : ℝ}
open Weighted (momentBound)

def rankEnd (μ : Weights W) (x : W → Vec I) (i : W) : ℕ :=
  (univ.filter fun j => frequency μ x i ≤ frequency μ x j).card

lemma rank_mass (μ : Weights W) (x : W → Vec I) (i : W) :
    rankEnd μ x i * frequency μ x i ^ 2 ≤ gramMoment μ x 4 := by
  let A := univ.filter fun j => frequency μ x i ≤ frequency μ x j
  rw [← frequency_total]
  calc
    _ = ∑ _j ∈ A, frequency μ x i ^ 2 := by rw [sum_const,nsmul_eq_mul]; rfl
    _ ≤ ∑ j ∈ A, frequency μ x j ^ 2 := sum_le_sum fun j hj =>
      pow_le_pow_left₀ (frequency_nonneg μ x i) (mem_filter.mp hj).2 _
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

lemma rank_cut (hd : 0 < δ) (hp : Prior μ x n d b a C) {i : W} {H : ℝ}
    (hu : momentBound a C 4 / δ^2 ≤ H) (hr : H < (rankEnd μ x i : ℝ)) :
    frequency μ x i ≤ δ := by
  have he := (rank_mass μ x i).trans (higher_prior hp 4)
  by_contra! hh
  have hk := (div_lt_iff₀ (show 0 < δ^2 by positivity)).mp (hu.trans_lt hr)
  exact hk.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hh.le 2)
    (Nat.cast_nonneg _)).trans he)

def after (μ : Weights W) (x : W → Vec I) (n H : ℝ) :=
  ∑ i with H < (rankEnd μ x i:ℝ) ∧ H < n*frequency μ x i, frequency μ x i ^ 2

lemma after_le (hd : 0 < δ) (hp : Prior μ x n d b a C) {H : ℝ}
    (hu : momentBound a C 4 / δ^2 ≤ H) (ht : t^2 ≤ H) :
    after μ x n H ≤ (slice μ x n t δ).mass := by
  rw [after,slice_mass]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hi',hr,hl⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi',ht.trans hl.le,rank_cut hd hp hu hr⟩
  exact fun _ _ _ => sq_nonneg _

end Band

end Residual

end Subthree.Frob
