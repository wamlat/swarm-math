import Subthree.RecoveryEntries

/-! The odd reference tensors vanish, even for the mixed coordinates. -/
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

def bias (a : A) := pluck (singles I J) (U.deviation Unit a fun _ => 1)
def cubic (a : A) := pluck (triples I J) (U.deviation (Option Bool) a fun _ => 1)
def quartic (a : A) := pluck (quads I J) (U.deviation Corners a fun _ => 1)

lemma dev_entry {B : Type} [Fintype B] [DecidableEq B] (a : A) (e : B → I ⊕ J) :
    U.deviation B a (fun _ => 1) e () =
    (D.part a).mean (fun w => ∏ t, U.normalized a w (e t) ()) - U.modelMoment B a e () := by
  rw [deviation,Weights.mean_const,one_smul]
  simp only [Matrix.sub_apply,moment,meanVec,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,one_mul,word_const,Weights.mean]

lemma odd_entry {B : Type} [Fintype B] [DecidableEq B] (ho : Odd (Fintype.card B))
    (a : A) (e : B → I ⊕ J) :
    U.deviation B a (fun _ => 1) e () =
    (D.part a).mean fun w => ∏ t, U.normalized a w (e t) () := by
  have := Wick.empty_odd ho
  simp [dev_entry,modelMoment,Wick.gaussian]

lemma bias_entry (a : A) (j : J) :
    U.bias a j () = (D.part a).mean fun w => U.v a w j () := by
  rw [bias,pluck,Matrix.of_apply,U.odd_entry (by simp)]
  simp only [Fintype.prod_unique]
  rfl

lemma cubic_entry (a : A) (j : J) (s : I × I) :
    U.cubic a j s =
      (D.part a).mean fun w => U.v a w j () * (U.u a w s.1 () * U.u a w s.2 ()) := by
  rw [cubic,pluck,Matrix.of_apply,U.odd_entry (by simp; exact ⟨1,rfl⟩)]
  simp only [Fintype.prod_option,Fintype.prod_bool]
  rfl

end Coordinates

end Subthree.Frob.Residual.Retain
