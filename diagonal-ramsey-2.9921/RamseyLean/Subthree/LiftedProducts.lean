import Subthree.BlockEncoding

/-! Choose the product maps for all exchanges simultaneously, independently of the pair of lists. -/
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

variable [Fintype I] [Fintype K] {E : ∀ B : Finset A, Matrix (Key B I) K ℝ}
  {w : Finset A → ℝ} {D : Finset A} {i j : A}

variable {t : W → Table A I} {z : W → Vec K} {n : ℕ}

structure Lift (D : Finset A) (i : A) (E : ∀ B : Finset A, Matrix (Key B I) K ℝ)
    (w : Finset A → ℝ) where
  mat (m : Move D i) : Matrix (Key (covered m.blocks)ᶜᶜ I) (Fin m.blocks.card → K) ℝ
  bound : ∀ m, Op (mat m) (∏ B ∈ m.blocks, w B)
  formula : ∀ m (x : A → I) (u : Vec K),
    (mat m*tensorPower m.blocks.card u) (pick (covered m.blocks)ᶜᶜ x) () =
      ∏ B ∈ m.blocks, (E B*u) (pick B x) ()

lemma Encodes.lift (h : Encodes t z E w) (D : Finset A) (i : A) :
    Nonempty (Lift D i E w) := by
  have hm := fun m : Move D i => m.represents h.operator h.weight
  unfold Represents at hm
  choose L hL he using hm
  exact ⟨⟨L,hL,he⟩⟩

omit [Nonempty I] in
lemma Lift.apply (L : Lift D i E w) (h : Encodes t z E w)
    (m : Move D i) (x : A → I) (u v : W) :
    (L.mat m*tensorPower m.blocks.card (z u-z v)) (pick (covered m.blocks)ᶜᶜ x) () =
      ∏ B ∈ m.blocks, (atCoord (t u) x B - atCoord (t v) x B) := by
  rw [L.formula]
  apply prod_congr rfl
  intro B hb
  rw [← h.delta B (m.proper hb) u v,Matrix.sub_apply]
  rfl

end Slots

end Subthree.Frob
