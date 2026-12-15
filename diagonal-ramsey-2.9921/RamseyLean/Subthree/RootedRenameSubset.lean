import Subthree.RootedRenameCell

/-! Changing names of slots restricts to the chosen block and to its complement. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable {u v : Space (Slots A I)} {u' v' : Space (Slots B I)} {e : A ≃ B}
open Cells
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {L : Type} {s : A → L} {t : B → L} (X Y : Side μ I L)

lemma block_rename (h : ∀ a, t (e a) = s a) {r : A → Prop} {q : B → Prop}
    (hq : ∀ a, r a ↔ q (e a)) :
    cumulantCell ((X.take t).left (Equiv.sumCompl q)) ((Y.take t).left (Equiv.sumCompl q)) =
    cumulantCell ((X.take s).left (Equiv.sumCompl r)) ((Y.take s).left (Equiv.sumCompl r)) :=
  cumulant_rename X Y (e := e.subtypeEquiv hq) (s := fun x => s x.val) (t := fun x => t x.val)
    (fun a => h a.val)

lemma rest_rename (h : ∀ a, t (e a) = s a) {r : A → Prop} {q : B → Prop}
    (hq : ∀ a, r a ↔ q (e a)) :
    momentCell ((X.take t).right (Equiv.sumCompl q)) ((Y.take t).right (Equiv.sumCompl q)) =
    momentCell ((X.take s).right (Equiv.sumCompl r)) ((Y.take s).right (Equiv.sumCompl r)) :=
  moment_rename X Y (e := e.subtypeEquiv (fun a => not_congr (hq a)))
    (s := fun x => s x.val) (t := fun x => t x.val) (fun a => h a.val)

end Subthree.Frob.Tensor.Rooted
