import Subthree.WickLinearHermite

/-! Bring either endpoint of a specified matrix factor to the front, with the other endpoint next. -/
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
variable {p q n : ℕ} {P : Matrix K K ℝ} {X b : Vec K} {T : Matrix K K ℝ}

abbrev Doubled (n : ℕ) := Bool × Fin n

def orient (s : Bool) : Bool ≃ Bool where
  toFun a := if a then s else !s
  invFun a := if a then s else !s
  left_inv a := by cases s <;> cases a <;> rfl
  right_inv a := by cases s <;> cases a <;> rfl

def exposePair (s : Bool) (r : Fin (n+1)) : Unit ⊕ Unit ⊕ Doubled n ≃ Doubled (n+1) :=
  (twoHeads _).symm.trans
    ((Equiv.sumCongr ((orient s).trans (Equiv.prodUnique Bool Unit).symm) (Equiv.refl _)).trans
      ((Equiv.prodSumDistrib Bool Unit (Fin n)).symm.trans
        (Equiv.prodCongr (Equiv.refl Bool) (firstFin r))))

lemma expose_first (s : Bool) (r : Fin (n+1)) : exposePair s r (.inl ()) = (s,r) :=
  Prod.ext rfl (firstFin_left r)

lemma expose_next (s : Bool) (r : Fin (n+1)) : exposePair s r (.inr (.inl ())) = (!s,r) :=
  Prod.ext rfl (firstFin_left r)

lemma expose_rest (s : Bool) (r : Fin (n+1)) (a : Doubled n) :
    exposePair s r (.inr (.inr a)) = (a.1,r.succAbove a.2) :=
  Prod.ext rfl (firstFin_right r a.2)

def extraPair (s : Bool) (r : Fin (n+1)) :
    Unit ⊕ Unit ⊕ Unit ⊕ Doubled n ≃ Unit ⊕ Doubled (n+1) :=
  ((twoHeads _).symm.trans ((Equiv.sumCongr (orient false) (Equiv.refl _)).trans
    (twoHeads _))).trans (Equiv.sumCongr (Equiv.refl Unit) (exposePair s r))

end Chaos

end Subthree.Frob.Residual.Retain
