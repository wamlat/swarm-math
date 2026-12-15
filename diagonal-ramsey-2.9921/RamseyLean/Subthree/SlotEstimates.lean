import Subthree.FlatteningCost

/-! Apply the two independent estimates to any cut in the labeled tensor. -/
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

variable [Fintype A] [Nonempty I]

variable {t : W → Table A I} {n : ℕ}

variable [Fintype I] [Fintype W] {μ : Weights W}

variable [Fintype J] {Z : Matrix J (A → I) ℝ} {c d : ℝ}

variable [Fintype V] {ν : Weights V}
  {p : W → Vec (Key B I)} {q : V → Vec (Key (S \ B) I)}

lemma independent_weave (hb : B ⊆ S) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : Op (slice Z B) c) (h₂ : Op (slice Z (S \ B)) c)
    (hp : gramMoment μ p 2 ≤ d^2) (hq : gramMoment ν q 2 ≤ d^2) :
    μ.mean (fun i => ν.mean fun j => ‖slice Z S*weave S B (p i) (q j)‖^2) ≤ (c*d)^2 := by
  have he := Finset.union_sdiff_of_subset hb
  simp only [weave_box hb,cutKeys]
  exact independent_le (x := p) (y := q) (Z := slice Z S)
    (e := joinKeys (cut_disjoint S B) he I) hc hd (front_op (cut_disjoint S B) he h₁ hc)
    (flip_op (cut_disjoint S B) he h₂ hc) hp hq

lemma variance_weave (hb : B ⊆ S) (Z : Matrix J (A → I) ℝ) (v : Vec (Key (S \ B) I))
    (hp : Residual.Variance μ p b) :
    μ.mean (fun i => ‖slice Z S*weave S B (p i) v‖^2) ≤ b*‖slice Z (S \ B)*v‖^2 := by
  have h := variance_le (slice Z S) (flipKey (cutKeys hb I)) v hp
  simp only [flip_box,← weave_box hb] at h
  unfold cutKeys at h
  rwa [join_flip,front_slice] at h

end Slots

end Subthree.Frob
