import Subthree.ChaosCross

/-! The empirical cross moment differs from the corresponding Gaussian integral by at most the product of operator costs times the tensor error. -/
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

lemma cross_integrable (a : A) (hf : Component d b f) (hg : Component e c g) (i : L) (j : N) :
    Integrable (fun x => f (U.referenceSample a x) i () * g (U.referenceSample a x) j ())
      (Frame.stdLaw (I ⊕ J)) := by
  obtain ⟨_,X,_,hX⟩ := hf
  obtain ⟨_,Y,_,hY⟩ := hg
  simp only [hX,hY,component_product]
  exact (U.reference_word a _).1

lemma cross_bound (a : A) (hf : Component d b f) (hg : Component e c g) :
    ‖U.crossGap a f g‖ ≤ b*c*‖U.deviation (Fin (d+e)) a (fun _ => 1)‖ := by
  obtain ⟨hb,X,hx,hX⟩ := hf
  obtain ⟨hc,Y,hy,hY⟩ := hg
  rw [funext hX,funext hY,U.cross_formula,mul_assoc]
  apply (hx _).trans
  apply mul_le_mul_of_nonneg_left _ hb
  apply (Op.right (Op.transpose hy hc) hc _).trans_eq
  rw [flat_norm]


end Coordinates

end Subthree.Frob.Residual.Retain
