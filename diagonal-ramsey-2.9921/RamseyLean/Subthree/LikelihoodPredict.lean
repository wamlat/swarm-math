import Subthree.LikelihoodHomogeneous

/-! Compare one weighted cell moment to its Gaussian tensor prediction. -/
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

def prediction (a : A) (Y : Vec (Fin d → I ⊕ J)) := ⟪U.modelMoment (Fin d) a,Y⟫

def contrast (a : A) (w : W → ℝ) (f : Vec (I ⊕ J) → ℝ) (s : ℝ) :=
  (D.part a).mean (fun v => w v * f (U.normalized a v)) - (D.part a).mean w * s

omit [Fintype V] in
lemma contrast_eq {f : V → Vec (I ⊕ J) → ℝ}
    (h : Realizes x T m p q b Y f) (a : A) (w : W → ℝ) (v : V) :
    U.contrast a w (f v) (U.prediction a (Y v)) =
      ⟪U.deviation (Fin d) a w,Y v⟫ := by
  simp only [contrast,h.2,prediction,deviation,pureWord,test_error]

theorem contrast_bound {f : V → Vec (I ⊕ J) → ℝ} (a : A) (w : W → ℝ)
    (h : Realizes x T m p q b Y f) (hc : 0 ≤ C)
    (hx : pairMoment ν m x p ≤ C^2) (ht : pairMoment ν m T q ≤ C^2) :
    ν.mean (fun v => |U.contrast a w (f v) (U.prediction a (Y v))|) ≤
      b * √C * ‖U.deviation (Fin d) a w‖ := by
  simp only [U.contrast_eq h]
  exact h.1.scaled U.size hc hx ht _


end Coordinates

end Subthree.Frob.Residual.Retain
