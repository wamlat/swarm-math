import Subthree.LoebCumulantIdentity

/-! Suppression of the conditional cumulants from the same-side growth hypothesis. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}
open ProbabilityTheory
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {f : Ω → ℝ}
open scoped RealInnerProductSpace
variable {ι κ : Type} [Countable ι] [Countable κ]
variable {I : ℕ → Type} [∀ i, Fintype (I i)] {J : Type}
  {X Z : Side μ I J} [Fintype A] [DecidableEq A]
variable {H : J → Ω → ℝ}
variable {hp : Monotone p} {z : Types p}

open Tensor

theorem Good.strict [Nonempty A] (h : Good X Z hp Y H z) (s : A → J) {b : A → ℝ}
    (hg : ∀ a, Growth μ (component X.X (s a)) (b a))
    (hb : ∑ a, b a < 2 * ((Fintype.card A:ℝ) - 1)) :
    cumulant (kernel μ p Y z) H s = 0 := by
  rw [h.cumulant_eq]
  exact growth_zero _ (X.take s) (Z.take s) hg hb z

theorem Good.three (h : Good X Z hp Y H z) (s : A → J) {G : Finset A} (hc : 3 ≤ G.card)
    (hg : ∀ a, Growth μ (component X.X (s a)) (if a ∈ G then 1 else 2)) :
    cumulant (kernel μ p Y z) H s = 0 := by
  let _ : Nonempty A := (Finset.card_pos.mp (show 0 < G.card by omega)).to_subtype
    |>.map Subtype.val
  rw [h.cumulant_eq]
  exact three_zero _ (X.take s) (Z.take s) hc hg z

theorem Good.moment_cumulant (h : Good X Z hp Y H z) (s : A → J) (a : A) :
    rawMoment (kernel μ p Y z) H s =
      ∑ q ∈ choices a, cumulant (kernel μ p Y z) H (subword s q) *
        rawMoment (kernel μ p Y z) H (remainder s q) := by
  rw [h.expansion s a]
  apply sum_congr rfl
  intro q hq
  let _ : Nonempty (Subtype q) := ⟨⟨a,(mem_filter.mp hq).2⟩⟩
  rw [h.cumulant_eq]

end Subthree.Frob.Loeb
