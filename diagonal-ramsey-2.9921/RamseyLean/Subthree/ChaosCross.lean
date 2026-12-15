import Subthree.ChaosCrossEntry

/-! The full matrix error for two homogeneous components is a bounded compression of a single tensor deviation. -/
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

def crossGap (a : A) (f : Vec (I ⊕ J) → Vec L) (g : Vec (I ⊕ J) → Vec N) :=
  Matrix.of fun i j =>
    (D.part a).mean (fun w => f (U.normalized a w) i () * g (U.normalized a w) j ()) -
    ∫ x, f (U.referenceSample a x) i () * g (U.referenceSample a x) j ()
      ∂Frame.stdLaw (I ⊕ J)

omit [Fintype L] [Fintype N] in
lemma cross_formula (a : A) (X : Matrix L (Fin d → I ⊕ J) ℝ)
    (Y : Matrix N (Fin e → I ⊕ J) ℝ) :
    U.crossGap a (fun w => X * pureWord d w) (fun w => Y * pureWord e w) =
      X * (flat (glue finSumFinEquiv (I ⊕ J)) (U.deviation (Fin (d+e)) a (fun _ => 1)) * Yᵀ) := by
  ext i j
  simp only [crossGap,Matrix.of_apply,component_product,← chaos_entry]
  rw [(U.reference_word a _).2]
  simp only [deviation,prediction,pureWord,Weights.mean_const,one_smul,inner_sub_left]
  congr 1
  rw [real_inner_comm,moment_test]
  simp only [one_mul,real_inner_comm _ (Tensor.box _ _ _)]


end Coordinates

end Subthree.Frob.Residual.Retain
