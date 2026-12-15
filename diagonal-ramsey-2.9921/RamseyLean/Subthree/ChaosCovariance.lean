import Subthree.ChaosSumBound

/-! The covariance comparison for any vector polynomial admitting the given finite expansion. -/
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
open FactorTerm
open MeasureTheory Regular
variable {L N S T' : Type} [Fintype L] [Fintype N] [Fintype S] [Fintype T']
  {a : A} {e : ℕ} {c : ℝ} {ds : S → ℕ} {es : T' → ℕ}
  {f : Vec (I ⊕ J) → Vec L} {g : Vec (I ⊕ J) → Vec N}

def referenceSecond (a : A) (f : Vec (I ⊕ J) → Vec L) :=
  Matrix.of fun i j =>
    ∫ x, f (U.referenceSample a x) i () * f (U.referenceSample a x) j ()
      ∂Frame.stdLaw (I ⊕ J)

def secondError (a : A) (f : Vec (I ⊕ J) → Vec L) :=
  ‖Quad.cov (D.part a) (fun w => f (U.normalized a w)) (fun _ => 1) - U.referenceSecond a f‖

lemma second_bound (a : A) (hf : Expansion ds b f) :
    U.secondError a f ≤ ∑ s, ∑ t, b*b*‖U.deviation (Fin (ds s + ds t)) a (fun _ => 1)‖ := by
  have he : U.secondError a f = ‖U.crossGap a f f‖ := by
    unfold secondError
    congr 1
    ext i j
    simp only [Matrix.sub_apply,Quad.cov_entry,one_mul,referenceSecond,crossGap,Matrix.of_apply]
  rw [he]
  exact U.cross_expansion a hf hf


end Coordinates

end Subthree.Frob.Residual.Retain
