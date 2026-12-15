import Subthree.RecoveryEven

/-! Whitened coordinates have exactly the required two marginal second moments. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}
open Localize (whitening retained white_covariance whitening_op Isotropic multiplier)
variable [DecidableEq W] [DecidableEq I] [DecidableEq J]
variable {m k l : ℕ} {D : Split μ A}
namespace Coordinates
variable (U : Coordinates D y z m δ)

lemma u_pair (a : A) (i j : I) :
    (D.part a).mean (fun w => U.u a w i () * U.u a w j ()) =
      (√(m:ℝ))⁻¹ * U.p a i j := by
  have h := whitened_cov (U.quad a) (Real.sqrt_pos.mpr U.size) U.threshold
  simpa only [Quad.cov_entry,one_mul,Matrix.smul_apply,smul_eq_mul] using!
    congrArg (fun M => M i j) h

lemma v_pair (a : A) (i j : J) :
    (D.part a).mean (fun w => U.v a w i () * U.v a w j ()) =
      (m:ℝ)⁻¹ * U.q a i j := by
  have h := whitened_cov (U.lin a) U.size U.threshold
  simpa only [Quad.cov_entry,one_mul,Matrix.smul_apply,smul_eq_mul] using!
    congrArg (fun M => M i j) h

lemma input_const (a : A) (x : Unit) (w : W) :
    U.input a w (.inl x) () = 1 := rfl

lemma input_lin (a : A) (j : J) (w : W) :
    U.input a w (.inr (.inl j)) () = √(m:ℝ) * U.v a w j () := rfl

lemma input_quad (a : A) (s : I × I) (w : W) :
    U.input a w (.inr (.inr s)) () =
      (1/√2) * (√(m:ℝ) * (U.u a w s.1 () * U.u a w s.2 ()) - U.p a s.1 s.2) := by
  change (1/√2) * (√(m:ℝ) * (U.u a w * (U.u a w)ᵀ) s.1 s.2 - U.p a s.1 s.2) = _
  simp [Matrix.mul_apply]

end Coordinates

end Subthree.Frob.Residual.Retain
