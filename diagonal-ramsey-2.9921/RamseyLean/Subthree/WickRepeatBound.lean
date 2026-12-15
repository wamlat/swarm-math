import Subthree.WickRepeatStep

/-! Repeated pair products are Lipschitz on bounded balls with a constant independent of the ambient dimension. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}
variable {I W : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (W i)]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {h : HasMoments μ x}
  {v z : Seq (Slots Bool I)} {M c : ℝ}
open Cells

def lip (M : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => M^k + M * lip M k

lemma repeated_bound (hv : ‖Ultra.image v‖ ≤ M) (hz : ‖Ultra.image z‖ ≤ M) (k : ℕ)
    (hk : Fintype.card D = k) (e : Bool × D ≃ A) :
    ‖Ultra.image (repeatOn e v) - Ultra.image (repeatOn e z)‖ ≤
      lip M k * ‖Ultra.image v - Ultra.image z‖ := by
  have hM := (norm_nonneg _).trans hv
  induction k generalizing A D with
  | zero =>
    have : IsEmpty D := Fintype.card_eq_zero_iff.mp hk
    rw [repeated_empty e v z,sub_self,norm_zero,lip,zero_mul]
  | succ k ih =>
    obtain ⟨d⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
    have hr : Fintype.card (Rest d) = k := by
      have he := Fintype.card_subtype_compl (fun x => x = d)
      simpa only [hk,Fintype.card_subtype_eq,Nat.add_sub_cancel] using he
    apply (repeated_step e d v z).trans
    rw [hr,lip,add_mul,mul_comm (M^k),mul_assoc]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv k) (norm_nonneg _)
    exact mul_le_mul hz (ih hr (Equiv.refl _)) (norm_nonneg _) hM


end Wick

end Subthree.Frob
