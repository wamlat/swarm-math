import Subthree.LoebRowLimit

/-! A single choice of types for all products and prescribed row functions, compatible with larger joint outcomes. -/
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

variable (X Z : Side μ I J) [Countable J]
  (q : κ → Level W) (r : ι → ∀ i, W i → ℝ)

omit [∀ i, Nonempty (W i)] in
theorem joint_levels :
    ∃ p : ℕ → Level W, Monotone p ∧ (∀ k, ∀ᶠ n in atTop, q k ≤ p n) ∧
      (∀ i, Sees p (r i)) ∧ Prepared X Z p := by
  let L : κ ⊕ (ι × ℕ) → Level W := Sum.elim q fun t => rowGrid (r t.1) t.2
  obtain ⟨p,hp,hq,ht⟩ := prepare X Z L
  exact ⟨p,hp,fun k => hq (.inl k),fun i n => (hq (.inr (i,n))).exists,
    ht p (Eventually.of_forall fun _ => le_rfl)⟩

theorem joint :
    ∃ (p : ℕ → Level W) (hp : Monotone p),
      (∀ k, ∀ᶠ n in atTop, q k ≤ p n) ∧
      (∀ i, Sees p (r i)) ∧ Prepared X Z p ∧
      ∀ᵐ z ∂typesLaw μ p, Valid X Z hp (coordinates X Z) (fun j ω => ω j) z := by
  obtain ⟨p,hp,hq,hr,ht⟩ := joint_levels X Z q r
  exact ⟨p,hp,hq,hr,ht,ht.valid hp (reads_coordinates X Z)⟩

end Subthree.Frob.Loeb
