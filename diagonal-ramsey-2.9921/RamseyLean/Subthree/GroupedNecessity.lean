import Subthree.GroupedRows

/-! A nonzero equal-split component is incompatible with the pairing rank conditions on the grouped tensor. -/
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
variable [∀ i, Nonempty (I i)] (h : Regime μ x n d b a c)
  (g : B ⊕ C ≃ A) (z : Seq (Slots A I)) (f : Mask W)

variable {P T : Test (Arr C I) (Arr C I)}

theorem EqualCase.no_ranks (e : EqualCase h g z f P T) :
    ¬ Trim.Ranks n (grouped g (testedMoment h g f T)) (grouped g (testedMoment h g f T)) := by
  intro hr
  have hc : 4 ≤ Fintype.card (Block B) := by
    change 4 ≤ Fintype.card (B ⊕ Unit)
    rw [Fintype.card_sum,Fintype.card_unit]
    have := e.high
    omega
  have hh : Nonempty B := Fintype.card_pos_iff.mp (by have := e.high; omega)
  obtain ⟨p⟩ := hh
  obtain ⟨H,F,hu⟩ := grouped_rows h g f p e.cost
  have hz := (inner_self_eq_zero (𝕜 := ℝ)).mp (Trim.moment_pairing h.grows hc hu hr)
  apply e.nonzero
  rw [e.common]
  apply norm_eq_zero.mp
  rw [← grouped_length g,hz,norm_zero]

end Retain

end Residual

end Subthree.Frob
