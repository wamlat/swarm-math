import Subthree.TensorFrame

/-! Testing a tensor against one specified block produces a tensor on the other slots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
namespace Tensor

variable {A B C D P Q : Type}

def contract (e : I × J ≃ K) (a : Vec I) (y : Vec K) : Vec J := (flat e y)ᵀ * a

lemma contract_test (e : I × J ≃ K) (a : Vec I) (b : Vec J) (y : Vec K) :
    ⟪box e a b,y⟫ = ⟪b,contract e a y⟫ := by
  rw [real_inner_comm,box_test,move_left]
  rfl

omit [Fintype J] [Fintype K] in
lemma contract_box (e : I × J ≃ K) (a x : Vec I) (y : Vec J) :
    contract e a (box e x y) = ⟪x,a⟫ • y := by
  rw [contract,box_flat,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  ext j
  simp [entries,Matrix.mul_apply,mul_comm]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

lemma contract_cross (e : B ⊕ C ≃ A) (p : A → Prop) [DecidablePred p]
    (a : Vec (B → I)) (y : Vec (A → I)) (hy : Factors p y) {c : ℝ} (hc : 0 ≤ c)
    (ha : Op (flat (splitBy (pl e p) I) a) c) :
    ‖contract (glue e I) a y‖ ≤ c * ‖y‖ := by
  let z := contract (glue e I) a y
  have h := slot_test e p a z y hy hc ha
  rw [contract_test,show contract (glue e I) a y = z from rfl,
    real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),pow_two,
    ← mul_assoc,mul_comm c,mul_assoc] at h
  rcases (norm_nonneg z).eq_or_lt with he | hp
  · change ‖z‖ ≤ _
    rw [← he]
    positivity
  exact le_of_mul_le_mul_left h hp

end Tensor
end Subthree.Frob
