import Subthree.CompressionCost

/-! A threshold argument replaces convex decomposition of a bounded positive contraction. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}


variable {H : ℝ} {F : Matrix I I ℝ} {G : Matrix J J ℝ}
namespace Middle
open Quad (kron kron_transpose)
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k m : ℕ}

variable {e f : I → ℝ}

omit [Fintype I] in
lemma few_high (h : ∀ t : Finset I, (∀ i ∈ t, 0 < e i) → t.card ≤ k →
    ∑ i ∈ t, f i ≤ η*k) (hk : 0 < k) (s : Finset I)
    (hs : ∀ i ∈ s, 0 < e i ∧ η < f i) : s.card ≤ k := by
  by_contra! he
  obtain ⟨t,ht,hk'⟩ := exists_subset_card_eq he.le
  have ht' := card_pos.mp (hk.trans_eq hk'.symm)
  have hh := sum_lt_sum_of_nonempty ht' (f := fun _ => η) (g := f)
    (fun i hi => (hs i (ht hi)).2)
  rw [sum_const,nsmul_eq_mul,hk',mul_comm] at hh
  exact hh.not_ge (h t (fun i hi => (hs i (ht hi)).1) hk'.le)

lemma threshold_sum (hk : 0 < k) (he : ∀ i, 0 ≤ e i) (hf : ∀ i, 0 ≤ f i)
    (hb : 0 ≤ b) (ha : 0 ≤ η) (hd : ∀ i, e i ≤ b/k) (ht : ∑ i, e i ≤ M*b)
    (h : ∀ t : Finset I, (∀ i ∈ t, 0 < e i) → t.card ≤ k → ∑ i ∈ t, f i ≤ η*k) :
    ∑ i, e i*f i ≤ (1+M)*η*b := by
  classical
  let s := univ.filter fun i => 0 < e i ∧ η < f i
  have hs (i : I) (hi : i ∈ s) := (mem_filter.mp hi).2
  have hh := h s (fun i hi => (hs i hi).1) (few_high h hk s hs)
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  calc
    _ ≤ ∑ i, ((if i ∈ s then b/k*f i else 0) + e i*η) := by
      apply sum_le_sum
      intro i _
      split
      · exact (mul_le_mul_of_nonneg_right (hd i) (hf i)).trans
          (le_add_of_nonneg_right (mul_nonneg (he i) ha))
      next hi =>
        rw [zero_add]
        rcases (he i).eq_or_lt with hi'|hi'
        · rw [← hi',zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left (le_of_not_gt fun hf' =>
          hi (mem_filter.mpr ⟨mem_univ _,hi',hf'⟩)) (he i)
    _ = b/k*(∑ i ∈ s, f i) + (∑ i, e i)*η := by
      rw [sum_add_distrib,← sum_filter,← mul_sum,← sum_mul]
      simp
    _ ≤ b/k*(η*k) + M*b*η := by gcongr
    _ = _ := by field_simp


end Middle

end Localize

end Residual

end Subthree.Frob
