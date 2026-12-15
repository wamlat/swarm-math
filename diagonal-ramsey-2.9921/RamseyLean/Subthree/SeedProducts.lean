import Subthree.SeedInterpolation

/-! An ordinary tensor product is the square-free expansion of the table supported on the singleton slots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

open Tensor Coupling Overlaps Observe Residual

variable {A W I J K : Type} [Fintype A] [DecidableEq A] [Fintype W] [Fintype I]
  [Nonempty I] [Fintype J] [Fintype K] {μ : Weights W} {t u v : W → Table A I}
  {Z : Matrix J (A → I) ℝ} {B C D S : Finset A} {R T : Finset (Finset A)}
  {a b c d H N L₀ : ℝ} {G F : ℕ → ℝ} {r : ℕ}

variable {X : A → W → Vec I} {i j : A}

def partialWord (X : A → W → Vec I) (S : Finset A) (w : W) : Vec (Key S I) :=
  word fun i : S => X i.val w

def rawTable (X : A → W → Vec I) (w : W) : Table A I :=
  fun B => if B.card = 1 then partialWord X B w else 0

omit [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I] [Fintype W] in
lemma partial_pick (X : A → W → Vec I) (S : Finset A) (w : W) (x : A → I) :
    partialWord X S w (pick S x) () = ∏ i ∈ S, X i w (x i) () :=
  Finset.prod_attach S (fun i => X i w (x i) ())

omit [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I] [Fintype W] in
lemma raw_pick (X : A → W → Vec I) (w : W) (x : A → I) (i : A) :
    atCoord (rawTable X w) x {i} = X i w (x i) () := by
  rw [atCoord,rawTable,ite_eq_left (card_singleton _),partial_pick,prod_singleton]

omit [Fintype I] [Fintype W] in
lemma raw_row (X : A → W → Vec I) (S : Finset A) :
    oneRow (rawTable X) S = partialWord X S := by
  funext w
  apply vec_ext
  intro x
  have hh : ∀ B, atCoord (rawTable X w) x B ≠ 0 → ∃ i, B = {i} := by
    intro B hb
    apply Finset.card_eq_one.mp
    by_contra he
    exact hb (by rw [atCoord,rawTable,ite_eq_right he]; rfl)
  rw [oneRow,expand_pick,series_singletons hh,partial_pick]
  exact prod_congr rfl fun i _ => raw_pick X w x i

end Slots

end Subthree.Frob
