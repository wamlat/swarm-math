import Subthree.RetentionCoordinates

/-! The mixed projection fixes each linear, constant and quadratic approximation on the pivot side. -/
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

def Fits (U : Coordinates D y z m δ) (g : W → W → ℝ) :=
  encode μ μ g * U.proj = encode μ μ g

lemma fit_of_test {g : W → W → ℝ} (t : A → W → Vec (Feature I J))
    (ht : ∀ i w, ⟪U.input (D.tag w) w,t (D.tag w) i⟫ = g i w) : U.Fits g := by
  have h := D.projection_terms U.factors μ t
  have he : (fun w i => ⟪U.input (D.tag w) w,t (D.tag w) i⟫) = Weighted.flip g :=
    funext fun w => funext fun i => ht i w
  change U.proj * encode μ μ (fun w i => ⟪U.input (D.tag w) w,t (D.tag w) i⟫) =
    encode μ μ (fun w i => ⟪U.input (D.tag w) w,t (D.tag w) i⟫) at h
  rw [he,Pivot.flip_encode] at h
  simpa only [Fits,Matrix.transpose_mul,U.isProj.symm,Matrix.transpose_transpose] using
    congrArg Matrix.transpose h

lemma fit_constant (g : W → A → ℝ) : U.Fits (fun i w => g i (D.tag w)) :=
  U.fit_of_test (fun a i => constantTest I J (g i a))
    (fun _ _ => constant_test _ _ _ _ _)

lemma fit_linear : U.Fits (linearFit D z U.lin δ) :=
  U.fit_of_test (fun a i => linearTest I m ((restore (U.lin a))ᵀ * z i))
    (fun _ _ => linear_test U.size _ _ _ _)

lemma fit_square (x : W → Vec K) (M : Matrix K I ℝ) :
    U.Fits (squareFit D x y U.quad M δ) := by
  apply U.fit_of_test (fun a i => squareTest J m (U.p a)
    ((restore (U.quad a))ᵀ * (Mᵀ * x i)))
  intro i w
  rw [input,square_test U.size,move_left,Matrix.transpose_transpose,move_left,
    Matrix.transpose_transpose]
  rfl


end Coordinates

end Subthree.Frob.Residual.Retain
