import Subthree.SeparatedRate

/-! When the left side contains no intact pair, each of its slots supplies one inverse power. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Retain
variable {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (I i)]
  [∀ i, DecidableEq (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

open scoped Classical

theorem Regime.crossing_rate (h : Regime μ x n d b a c) (g : B ⊕ C ≃ A)
    (e : Bool × D ≃ A) (f : D → Mask W) (he : ∀ j, ¬∀ t, inside g e j t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in U, Op
      (flat (glue g (I i)) ((pairedVector h.moments e f).val i)) (M/(n i:ℝ)^Fintype.card B) := by
  choose w hw hh using fun j => h.pair_rate (inside g e j) (he j) (f j)
  refine ⟨∏ j, w j,prod_nonneg fun j _ => hw j,?_⟩
  filter_upwards [eventually_all.mpr hh] with i hi
  let r := fun j => w j/(n i:ℝ)^Fintype.card (Pos (inside g e j))
  have hr : (∏ j, r j) = (∏ j, w j)/(n i:ℝ)^Fintype.card B := by
    simp only [r,prod_div_distrib,prod_pow_eq_pow_sum,count_slots]
  rw [← hr]
  intro _ _ Z
  exact blocks_op g e (fun j => (mass Bool h.moments (f j)).val i) r
    (fun j => div_nonneg (hw j) (by positivity)) hi Z

end Retain

end Residual

end Subthree.Frob
