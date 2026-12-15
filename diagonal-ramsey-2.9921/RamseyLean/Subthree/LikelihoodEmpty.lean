import Subthree.LikelihoodRelabel

/-! The empty Gaussian moment has one matching and agrees with every weighted prediction of a constant. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Localize (prodVec productRows kron_product)
open scoped Classical
variable {L : Type} [Fintype L] {p q d e r₁ r₂ : ℕ} {a c : ℝ}
  {x : V → Vec I} {z : V → Vec J} {u : V → Vec K} {v : V → Vec L}

omit [Fintype K] in
lemma empty_gaussian (u : Vec (Bool → K)) :
    Wick.gaussian (Fin 0) u = word (fun _ : Fin 0 => (0 : Vec K)) := by
  let : Unique (Wick.Matching (Fin 0)) :=
    { default := Wick.matching (Equiv.equivOfIsEmpty (Bool × Fin 0) (Fin 0))
      uniq := fun _ => Subsingleton.elim _ _ }
  rw [Wick.gaussian,Fintype.sum_unique]
  ext i
  simp [Tensor.copies,Tensor.vec,word,Wick.Idx]

omit [Fintype K] in
lemma empty_deviation (μ : Weights W) (y : W → Vec K) (w : W → ℝ) (u : Vec (Bool → K)) :
    moment μ (fun i => word fun _ : Fin 0 => y i) w -
      μ.mean w • Wick.gaussian (Fin 0) u = 0 := by
  rw [empty_gaussian,sub_eq_zero]
  ext i
  simp [moment,meanVec,word,Tensor.vec,Matrix.sum_apply,Weights.mean]

end Subthree.Frob.Residual.Retain
