import Subthree.LoebRepresent

/-! The graph sequence supplies all the conditional moments for a countable collection of mixed Gram tests. -/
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

theorem conditional_moments (T : ι → TestArray μ) (q : κ → Level W) :
    ∃ (p : ℕ → Level W) (hp : Monotone p),
      (∀ k, ∀ᶠ n in atTop, q k ≤ p n) ∧
      ∀ᵐ z ∂typesLaw μ p, ∀ i : ι,
        Integrable (fun ω => ω i) (kernel μ p (observed T) z) ∧
        (∫ ω, ω i ∂kernel μ p (observed T) z) =
          (path μ hp).atLimit (momentCell (T i).X (T i).Y) z ∧
        Identity (path μ hp) (T i).X (T i).Y (T i).a z := by
  obtain ⟨p,hp,hq,ht⟩ := universal_sequence T q
  exact ⟨p,hp,hq,simultaneous T hp (ht p (Eventually.of_forall fun _ => le_rfl))
    (observed_meas T) (fun i ω => ω i) (observed_represents T)⟩

end Subthree.Frob.Loeb
