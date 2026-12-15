import Subthree.PairCut

/-! Attaching a fixed block on either side defines a continuous
linear map between the limiting Hilbert spaces. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

variable (e : B ⊕ C ≃ A)

def attachRight (y : Seq (Slots C I)) : Maps (Slots B I) (Slots A I) where
  A i :=
    { toFun := fun z => box (glue e (I i)) z (y.val i)
      map_add' := by
        intro u v
        ext
        simp only [box,vec,Matrix.add_apply,Matrix.of_apply,add_mul]
      map_smul' := by
        intro r u
        ext
        simp only [box,vec,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,
          RingHom.id_apply,mul_assoc] }
  C := ‖image y‖ + 1
  nn := by positivity
  bound := by
    filter_upwards [(image_norm y).eventually (ge_mem_nhds (show ‖image y‖ < ‖image y‖ + 1 by
      linarith))] with i hi
    intro z
    change ‖box (glue e (I i)) z (y.val i)‖ ≤ _
    rw [box_norm,mul_comm]
    exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

def attachLeft (x : Seq (Slots B I)) : Maps (Slots C I) (Slots A I) where
  A i :=
    { toFun := fun z => box (glue e (I i)) (x.val i) z
      map_add' := by
        intro u v
        ext
        simp only [box,vec,Matrix.add_apply,Matrix.of_apply,mul_add]
      map_smul' := by
        intro r u
        ext
        simp only [box,vec,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,
          RingHom.id_apply,mul_left_comm r] }
  C := ‖image x‖ + 1
  nn := by positivity
  bound := by
    filter_upwards [(image_norm x).eventually (ge_mem_nhds (show ‖image x‖ < ‖image x‖ + 1 by
      linarith))] with i hi
    intro z
    change ‖box (glue e (I i)) (x.val i) z‖ ≤ _
    rw [box_norm]
    exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

lemma attach_left (x : Seq (Slots B I)) (y : Seq (Slots C I)) :
    (attachLeft e x).lift (image y) = image (combine e x y) := Maps.lift_image _ _

lemma attach_right (x : Seq (Slots B I)) (y : Seq (Slots C I)) :
    (attachRight e y).lift (image x) = image (combine e x y) := Maps.lift_image _ _

end Tensor
end Subthree.Frob
