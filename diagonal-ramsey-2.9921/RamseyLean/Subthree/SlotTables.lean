import Subthree.SlotProduct

/-! Evaluate the coefficient expansion coordinatewise. The value on a block is independent of all outside coordinates. -/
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

abbrev Table (A I : Type) := ∀ S : Finset A, Vec (Key S I)

def atCoord (t : Table A I) (x : A → I) (S : Finset A) := t S (pick S x) ()

def expand (t : Table A I) : Table A I :=
  fun S => Tensor.vec fun u => series (atCoord t (extendKey S u)) S

lemma series_local (h : ∀ B ⊆ S, β B = γ B) : series β S = series γ S := by
  by_cases hs : S.Nonempty
  · have he := change_proper hs (fun B hb => h B (cut_sub hb))
    exact sub_eq_zero.mp (he.trans (sub_eq_zero.mpr (h S Subset.rfl)))
  · rw [not_nonempty_iff_eq_empty.mp hs,series,series,coeff_empty,coeff_empty]

lemma expand_pick (t : Table A I) (S : Finset A) (x : A → I) :
    expand t S (pick S x) () = series (atCoord t x) S := by
  unfold expand Tensor.vec
  rw [Matrix.of_apply]
  apply series_local
  intro B hb
  rw [atCoord,atCoord,pick_sub (pick_extend S (pick S x)) hb]

omit [Fintype A] in
lemma vec_ext {u v : Vec (Key S I)} (h : ∀ x : A → I, u (pick S x) () = v (pick S x) ()) :
    u = v := by
  ext q j
  obtain ⟨x,rfl⟩ := pick_surj S q
  cases j
  exact h x

end Slots

end Subthree.Frob
