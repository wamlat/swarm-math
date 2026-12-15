import Subthree.LeftAction

/-! Orthogonality to every left action allows exact recovery in the limiting space by a single right projection. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Retain
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

  {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]

variable (g : B ⊕ C ≃ A) (z y : Seq (Slots A I))

lemma right_respects (P : Test (Arr C I) (Arr C I)) (he : image z = image y) :
    image (applyRight g g z P) = image (applyRight g g y P) := by
  let w := applyRight g g z P
  let v := applyRight g g y P
  have hu : ∀ t : Seq (Slots A I), ⟪image w,image t⟫ = ⟪image v,image t⟫ := by
    intro t
    unfold w v
    rw [test_adjoint,test_adjoint,he]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_zero
  rw [← real_inner_self_eq_norm_sq,inner_sub_right,inner_sub_left,inner_sub_left,
    hu,hu,sub_self,sub_self,sub_self]

theorem recover (h : ∀ L : Test (Arr B I) (Arr B I),
    ⟪image (act g z L),image y - image z⟫ = 0) :
    ∃ P : Test (Arr C I) (Arr C I), image z = image (applyRight g g y P) := by
  choose P L hp hl he using fun i => separate (mat g z i) (mat g y i - mat g z i)
  let Q : Test (Arr C I) (Arr C I) :=
    ⟨P,Eventually.of_forall fun i => (hp i).bound⟩
  let R : Test (Arr B I) (Arr B I) := ⟨L,Eventually.of_forall hl⟩
  refine ⟨Q,dist_eq_zero.mp (sq_zero ?_)⟩
  have ht := (mat_pair g (act g z R) y).sub (mat_pair g (act g z R) z)
  rw [← inner_sub_right,h] at ht
  apply le_of_tendsto_of_tendsto' (mat_limit g z (applyRight g g y Q)) ht
  intro i
  have hu := he i
  rw [add_sub_cancel,inner_sub_right] at hu
  simp only [acted,applied]
  exact hu

end Retain

end Residual

end Subthree.Frob
