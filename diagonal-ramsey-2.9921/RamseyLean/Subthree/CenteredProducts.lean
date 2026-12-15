import Subthree.TableUpdate

/-! Tensoring a centered family with a fixed vector on either side preserves centeredness. -/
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

variable [Nonempty I]

variable [Fintype W] {μ : Weights W}

omit [Nonempty I] [DecidableEq A] in
lemma centered_left [Fintype I] [Fintype J] [Fintype K]
    (e : I × J ≃ K) {u : W → Vec I} (h : Centered μ u) (v : Vec J) :
    Centered μ (fun i => Tensor.box e (u i) v) := by
  rw [centered_iff]
  intro z
  simp only [box_test,h.pair]

omit [Nonempty I] [DecidableEq A] in
lemma centered_right [Fintype I] [Fintype J] [Fintype K]
    (e : I × J ≃ K) (u : Vec I) {v : W → Vec J} (h : Centered μ v) :
    Centered μ (fun i => Tensor.box e u (v i)) := by
  rw [centered_iff]
  intro z
  simp only [box_test]
  exact (h.map (Tensor.flat e z)).reverse u

variable [Fintype I]

lemma weave_left (hb : B ⊆ S) {u : W → Vec (Key B I)} (h : Centered μ u)
    (v : Vec (Key (S \ B) I)) :
    Centered μ (fun i => weave S B (u i) v) :=
  centered_left (cutKeys hb I) h v

lemma weave_right (hb : B ⊆ S) (u : Vec (Key B I)) {v : W → Vec (Key (S \ B) I)}
    (h : Centered μ v) : Centered μ (fun i => weave S B u (v i)) :=
  centered_right (cutKeys hb I) u h

end Slots

end Subthree.Frob
