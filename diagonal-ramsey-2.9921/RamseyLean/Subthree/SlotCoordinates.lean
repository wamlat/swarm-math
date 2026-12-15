import Subthree.SymmetricDifference

/-! Restrict full coordinates to any block and extend them using a fixed outside value. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

open Tensor Coupling Overlaps Observe

variable {I J K W V : Type} {x y : A → I}

abbrev Key (S : Finset A) (I : Type) := ↥S → I

def pick (S : Finset A) (x : A → I) : Key S I := fun a => x a.val

omit [DecidableEq A] in
lemma pick_eq : pick S x = pick S y ↔ ∀ a ∈ S, x a = y a := by
  constructor
  · exact fun h a ha => congrFun h ⟨a,ha⟩
  · exact fun h => funext fun a => h a.val a.property

omit [DecidableEq A] in
lemma pick_sub (h : pick S x = pick S y) (hb : B ⊆ S) : pick B x = pick B y :=
  pick_eq.mpr fun a ha => pick_eq.mp h a (hb ha)

def splice (S : Finset A) (u : Key S I) (x : A → I) (a : A) :=
  if h : a ∈ S then u ⟨a,h⟩ else x a

lemma pick_splice (S : Finset A) (u : Key S I) (x : A → I) :
    pick S (splice S u x) = u := by
  funext a
  simp only [pick,splice,dite_eq_left a.property]

lemma disjoint_splice (hd : Disjoint S B) (u : Key S I) (x : A → I) :
    pick B (splice S u x) = pick B x := by
  apply pick_eq.mpr
  intro a ha
  simp [splice,disjoint_right.mp hd ha]

variable [Nonempty I]

def extendKey (S : Finset A) (u : Key S I) : A → I :=
  splice S u (fun _ => Classical.choice ‹Nonempty I›)

lemma pick_extend (S : Finset A) (u : Key S I) : pick S (extendKey S u) = u :=
  pick_splice _ _ _

lemma pick_surj (S : Finset A) : Function.Surjective (pick S (I := I)) :=
  fun u => ⟨extendKey S u,pick_extend _ _⟩

end Slots

end Subthree.Frob
