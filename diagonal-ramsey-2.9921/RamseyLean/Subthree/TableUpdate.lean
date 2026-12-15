import Subthree.TableExpansion

/-! A local correction affects precisely the coefficients containing the corrected block. -/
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

variable {r t u v : Table A I}

def Only (B : Finset A) (t u : Table A I) := ∀ C, C ≠ B → t C = u C

variable (h : Only B t u)
include h

lemma Only.skip (hn : ¬ B ⊆ S) : expand t S = expand u S := by
  exact expand_congr fun C hc => h C (fun he => hn (he ▸ hc))

lemma Only.at_block (hb : B.Nonempty) :
    expand t B - expand u B = t B - u B := by
  apply vec_ext
  intro x
  simp only [Matrix.sub_apply,expand_pick]
  apply change_proper hb
  intro C hc
  rw [atCoord,atCoord,h C (Finset.ssubset_iff_subset_ne.mp (mem_cuts.mp hc).2).2]

lemma Only.above (hb : B.Nonempty) (hu : B ⊆ S) :
    expand t S = expand u S + weave S B (t B-u B) (expand u (S \ B)) := by
  apply vec_ext
  intro x
  rw [Matrix.add_apply,expand_pick,expand_pick,weave_pick hu,expand_pick,Matrix.sub_apply]
  exact (series_change hb (β := atCoord u x) (γ := atCoord t x)
    (fun C hc => by rw [atCoord,atCoord,h C hc]) S).trans (by rw [ite_eq_left hu]; rfl)

end Slots

end Subthree.Frob
