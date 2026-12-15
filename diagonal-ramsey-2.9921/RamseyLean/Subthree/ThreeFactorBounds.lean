import Subthree.ThreeFactorTest

/-! Supply the ordinary singleton energy and uniform fourth moments of the remaining power and grouped input. -/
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

open Grouping
open Localize.Fork (joinInput identity_op)
open Quad (kron kron_op)
variable {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
  {h : Regime μ x n d b a c} {g : B ⊕ C ≃ A} {z : Seq (Slots A I)} {f : Mask W}
  {P T : Test (Arr C I) (Arr C I)} {r : ℕ}

open Coupling

lemma Regime.one_size (h : Regime μ x n d b a c) :
    ∀ᶠ i in U, 0 < (n i:ℝ) ∧ energy (μ i) (copiesOf Unit (x i)) ≤ d*n i := by
  filter_upwards [h.prior] with i hi
  refine ⟨hi.power,(μ i).mean_le fun j => ?_⟩
  rw [copiesOf,word_norm,Fintype.prod_unique]
  exact hi.size _

lemma Regime.three_fourth (h : Regime μ x n d b a c) (f : Mask W)
    (T : Test (Arr C I) (Arr C I)) (D : Type) [Fintype D] [DecidableEq D] :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in U, gramMoment (μ i) (copiesOf D (x i)) 4 ≤ M ∧
      gramMoment (μ i) (input x f T i) 4 ≤ M := by
  obtain ⟨H,_,hf⟩ := mask_bound f
  let F := Weighted.momentBound a c
  let L := powerCost D F 4
  let R := weightedCost (powerCost C F) H 4
  refine ⟨max 1 (max L R),one_pos.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h.prior,hf,T.bound] with i hi hu ht
  have hx := Slots.prior_envelope hi
  exact ⟨(copies_moments D hx 4).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (compressed_bound ht hu hx 4).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end Retain

end Residual

end Subthree.Frob
