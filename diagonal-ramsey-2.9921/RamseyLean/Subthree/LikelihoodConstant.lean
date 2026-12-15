import Subthree.LikelihoodRead

/-! The empty product has zero row degree and zero coefficient degrees. -/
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
open Quad (vectorize vectorize_norm flatten)
variable {P S : Matrix I I ℝ} {T : V → Matrix I I ℝ} {y : V → Vec (I × I)}
variable {R : Matrix I K ℝ}

omit [Fintype V] in
lemma observable_one (K : Type) [Fintype K] (x : V → Vec I) (z : V → Vec J) (n : ℝ) :
    Observable x z n 0 0 0 1 (fun _ (_ : Vec K) => 1) := by
  let e := pureWord 0 (0 : Vec K)
  refine ⟨fun _ => e,?_,?_⟩
  · rw [Nat.zero_add,pow_zero,Real.sqrt_one,mul_one]
    apply form_unit
    intro i j
    simp [e,pureWord,word_norm]
  intro i w
  simp [e,pureWord,word_inner]

end Subthree.Frob.Residual.Retain
