import Subthree.LikelihoodInvolution

/-! Restriction of a pairing to each fiber of the coordinate assignment. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open MeasureTheory ProbabilityTheory Regular
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {n d k : ℕ}
open Wick
variable [DecidableEq I] (t : A → I)

def Compatible (t : A → I) (m : Matching A) : Prop :=
  ∀ a, t (m.val a) = t a

abbrev Within (t : A → I) := {m : Matching A // Compatible t m}

omit [Fintype I] [DecidableEq I] in
def fiberMate (m : Within t) (i : I) (a : Fiber t i) : Fiber t i :=
  ⟨m.val.val a.val,(m.property a.val).trans a.property⟩

def onFibers (m : Within t) (i : I) : Matching (Fiber t i) :=
  ⟨fiberMate t m i,matching_of_involution
    (fun _ h => partner_ne m.val _ (congrArg Subtype.val h))
    (fun a => Subtype.ext (partner_twice m.val a.val))⟩

def merged (y : ∀ i, Matching (Fiber t i)) (a : A) :=
  ((y (t a)).val ⟨a,rfl⟩).val

omit [Fintype I] in
lemma merged_apply (y : ∀ i, Matching (Fiber t i)) (i : I) (a : Fiber t i) :
    merged t y a.val = ((y i).val a).val := by
  rcases a with ⟨a,rfl⟩
  rfl

end Subthree.Frob.Residual.Retain
