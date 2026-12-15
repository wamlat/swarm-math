import Subthree.ChaosExpansion

/-! The product of two output coordinates is a single linear test on the combined row tensor. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open scoped Classical
variable {d e p q : ℕ} {L S T : Type} [Fintype L] [Fintype S] [Fintype T]
  {f : Vec K → Vec I} {g : Vec K → Vec J} {ds : S → ℕ} {es : T → ℕ}
  {a c : ℝ}

def rowTest (X : Matrix I J ℝ) (i : I) := Tensor.vec fun j => X i j

omit [Fintype I] in
lemma rowTest_mul (X : Matrix I J ℝ) (i : I) (v : Vec J) :
    (X * v) i () = ⟪v,rowTest X i⟫ := by
  rw [real_inner_comm,entries]
  rfl

omit [Fintype I] [Fintype J] in
lemma component_product (X : Matrix I (Fin d → K) ℝ) (Y : Matrix J (Fin e → K) ℝ)
    (i : I) (j : J) (w : Vec K) :
    (X * pureWord d w) i () * (Y * pureWord e w) j () =
      ⟪pureWord (d+e) w,Tensor.box (glue finSumFinEquiv K) (rowTest X i) (rowTest Y j)⟫ := by
  rw [rowTest_mul,rowTest_mul,pureWord,pureWord,pureWord,
    word_split (finSumFinEquiv (m := d) (n := e)) (fun _ => w),box_inner]

omit [Fintype I] [Fintype J] in
lemma chaos_entry (X : Matrix I (Fin d → K) ℝ) (Y : Matrix J (Fin e → K) ℝ)
    (i : I) (j : J) (z : Vec (Fin (d+e) → K)) :
    ⟪z,Tensor.box (glue finSumFinEquiv K) (rowTest X i) (rowTest Y j)⟫ =
      (X * (flat (glue finSumFinEquiv K) z * Yᵀ)) i j := by
  rw [box_test,real_inner_comm,entries]
  simp only [Matrix.mul_apply,rowTest,Tensor.vec,Matrix.of_apply,Matrix.transpose_apply]

end Subthree.Frob.Residual.Retain
