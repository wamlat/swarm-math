import Subthree.LikelihoodMatrixProduct

/-! Each matrix multiplication costs exactly one factor of the Frobenius norm of the support projection. -/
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

omit [Fintype V] in
lemma matrix_form (x : V → Vec J) (z : V → Vec (I × I)) (h : ∀ i, T i = -flatten (z i)) :
    Form x z 0 1 1 (fun i => vectorize (T i)) := by
  apply form_unit
  intro i j
  simp only [h,pow_zero,one_mul,pow_one]
  rw [← flat_inner (Equiv.refl _)]
  change ⟪-flatten (z i),-flatten (z j)⟫ = _
  rw [inner_neg_left,inner_neg_right,neg_neg]
  exact flat_inner _ _ _

omit [Fintype V] in
theorem matrix_power [DecidableEq I] (x : V → Vec J) (z : V → Vec (I × I)) (h : ∀ i, T i = -flatten (z i))
    (hp : ∀ i, P * T i = T i) (d : ℕ) :
    Form x z 0 (d+1) (‖P‖^d) (fun i => vectorize ((T i)^(d+1))) := by
  have ht := matrix_form x z h
  induction d with
  | zero => simpa only [Nat.zero_add,pow_zero,pow_one] using ht
  | succ d ih =>
    have hr := Form.matrix_mul (T := fun i => (T i)^(d+1)) hp ih ht
    simp only [mul_one,Nat.zero_add] at hr
    simpa only [pow_succ' ‖P‖ d,pow_succ (T _) (d+1)] using hr

end Subthree.Frob.Residual.Retain
