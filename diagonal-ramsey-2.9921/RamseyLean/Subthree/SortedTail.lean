import Subthree.FrequencyRank

/-! Every decreasing listing of the eigenvalues gives a sum bounded by the tail with tied endpoint ranks. -/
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

lemma rank_in_order (e : Fin (Fintype.card W) ≃ W) (he : Antitone (frequency μ x ∘ e))
    (i : Fin (Fintype.card W)) :
    i.val+1 ≤ rankEnd μ x (e i) := by
  have hs : (Finset.Iic i).image e ⊆ univ.filter fun j =>
      frequency μ x (e i) ≤ frequency μ x j := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _,he (mem_Iic.mp hk)⟩
  have hu := card_le_card hs
  rw [card_image_of_injective _ e.injective,Fin.card_Iic] at hu
  exact hu

def orderedTail (μ : Weights W) (x : W → Vec I) (n H : ℝ)
    (e : Fin (Fintype.card W) ≃ W) :=
  ∑ i with H < ((i.val+1:ℕ):ℝ) ∧ H < n*frequency μ x (e i), frequency μ x (e i) ^ 2

lemma ordered_le (e : Fin (Fintype.card W) ≃ W) (he : Antitone (frequency μ x ∘ e))
    (n H : ℝ) : orderedTail μ x n H e ≤ after μ x n H := by
  rw [orderedTail,after,sum_filter,sum_filter,← Equiv.sum_comp e]
  apply sum_le_sum
  intro i _
  split
  · next h =>
      rw [ite_eq_left (show H < (rankEnd μ x (e i):ℝ) ∧ H < n*frequency μ x (e i) from
        ⟨h.1.trans_le (Nat.cast_le.mpr (rank_in_order e he i)),h.2⟩)]
  split <;> positivity

end Band

end Residual

end Subthree.Frob
