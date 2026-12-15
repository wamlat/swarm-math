import Subthree.WickPartial

/-! The fixed points recover the marked slots and every other orbit recovers a unique pair. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Wick
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B D K I J S T : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype K]
  [Fintype I] [Fintype J] [Fintype S] [Fintype T] [DecidableEq A] [DecidableEq B]
  [DecidableEq D] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {c d : A → A → ℝ}
variable {x : A → ℝ} {y : B → ℝ} {v : B → B → ℝ}

def closeAll (p : Σ t : A → Bool, Matching (Fiber t false)) : PartialMatching A :=
  ⟨closePairs p.1 p.2,close_twice _ _⟩

def marks (f : PartialMatching A) (a : A) := decide (f.val a = a)

lemma close_recovers (t : A → Bool) (m : Matching (Fiber t false)) :
    marks (closeAll ⟨t,m⟩) = t := funext (close_marks t m)

lemma close_inj : Function.Injective (closeAll (A := A)) := by
  rintro ⟨t,m⟩ ⟨u,n⟩ h
  have hu := congrArg marks h
  rw [close_recovers,close_recovers] at hu
  subst u
  congr 1
  apply Subtype.ext
  funext a
  apply Subtype.ext
  rw [← closed,← closed]
  exact congrFun (congrArg Subtype.val h) a.val

def pairRest (f : PartialMatching A) (a : Fiber (marks f) false) : Fiber (marks f) false :=
  ⟨f.val a.val,by
    have ha := a.property
    simpa [marks,f.property a.val,eq_comm] using ha⟩

def restrictPairs (f : PartialMatching A) : Matching (Fiber (marks f) false) :=
  ⟨pairRest f,matching_of_involution (by
    intro a h
    have ha := a.property
    have he : f.val a.val = a.val := congrArg Subtype.val h
    simp [marks,he] at ha) (fun a => Subtype.ext (f.property a.val))⟩

lemma close_surj : Function.Surjective (closeAll (A := A)) := by
  intro f
  refine ⟨⟨marks f,restrictPairs f⟩,Subtype.ext (funext fun a => ?_)⟩
  change closePairs (marks f) (restrictPairs f) a = f.val a
  by_cases h : f.val a = a
  · simp [closePairs,marks,h]
  rw [closePairs,dite_eq_left (show marks f a = false by simp [marks,h])]
  rfl

def partialEquiv (A : Type) [Fintype A] [DecidableEq A] :
    (Σ t : A → Bool, Matching (Fiber t false)) ≃ PartialMatching A :=
  Equiv.ofBijective closeAll ⟨close_inj,close_surj⟩

end Chaos

end Subthree.Frob.Residual.Retain
