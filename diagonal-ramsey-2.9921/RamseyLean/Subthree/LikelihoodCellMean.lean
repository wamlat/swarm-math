import Subthree.LikelihoodPredict

/-! Sum the weighted moment discrepancies over the finite cell partition. -/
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
variable {d p q : ℕ}
  {x : V → Vec J} {T : V → Vec (I × I)} {Y : V → Vec (Fin d → I ⊕ J)}

def Models (a : A) (x : V → Vec J) (T : V → Vec (I × I)) (d p q : ℕ) (b : ℝ)
    (f : V → Vec (I ⊕ J) → ℝ) (s : V → ℝ) :=
  ∃ Y : V → Vec (Fin d → I ⊕ J), Realizes x T m p q b Y f ∧
    ∀ v, s v = U.prediction a (Y v)

def loss (ν : Weights V) (w : A → W → ℝ) (f : A → V → Vec (I ⊕ J) → ℝ)
    (s : A → V → ℝ) :=
  D.law.mean fun a => ν.mean fun v => |U.contrast a (w a) (f a v) (s a v)|

theorem model_bound {f : A → V → Vec (I ⊕ J) → ℝ} {s : A → V → ℝ}
    {x : A → V → Vec J} {T : A → V → Vec (I × I)} (w : A → W → ℝ)
    (h : ∀ a, U.Models a (x a) (T a) d p q b (f a) (s a)) (hc : 0 ≤ C)
    (hx : ∀ a, pairMoment ν m (x a) p ≤ C^2) (ht : ∀ a, pairMoment ν m (T a) q ≤ C^2) :
    U.loss ν w f s ≤ b * √C * D.law.mean (fun a => ‖U.deviation (Fin d) a (w a)‖) := by
  unfold loss
  rw [← Weights.mean_scale]
  apply D.law.mean_mono
  intro a
  obtain ⟨Y,hy,hs⟩ := h a
  simp only [hs]
  exact U.contrast_bound a (w a) hy hc (hx a) (ht a)


end Coordinates

end Subthree.Frob.Residual.Retain
