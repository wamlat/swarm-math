import Subthree.RunRegularPlacement

/-! Read a block of a joint observation by a matrix of operator norm at most one. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Features
open _root_.Matrix Rates
variable {I J K W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype W] [Fintype V]
  {μ σ ρ τ : Weights W} {ν γ : Weights V}
  {n : ℕ} {B C D : ℝ} {z : W → Vec I} {x : W → Vec J} {y : W → Vec K}

def pick (e : J ↪ I) : Matrix J I ℝ := by
  classical
  exact Matrix.of (fun j i => if e j = i then 1 else 0)

omit [Fintype J] [Fintype K] in
lemma pick_mul (e : J ↪ I) (A : Matrix I K ℝ) (j : J) (k : K) :
    (pick e * A) j k = A (e j) k := by
  classical
  simp [Matrix.mul_apply,pick]

lemma pick_op (e : J ↪ I) : Op (pick e) 1 := by
  classical
  apply Op.of_action zero_le_one
  intro v
  simp only [pick,Matrix.of_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,
    ↓reduceIte,one_pow]
  have h : ∑ j, (v (e j))^2 = ∑ i ∈ univ.image e, (v i)^2 :=
    by rw [sum_image e.injective.injOn]
  rw [h]
  exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

def Block (z : W → Vec I) (x : W → Vec J) : Prop :=
  ∃ U : Matrix J I ℝ, Op U 1 ∧ ∀ w, U*z w = x w

omit [Fintype W] in
lemma read (e : J ↪ I) (h : ∀ w j, z w (e j) () = x w j ()) : Block z x := by
  refine ⟨pick e,pick_op e,fun w => ?_⟩
  ext j t
  rw [pick_mul]
  exact h w j


end Features

end Subthree
