import Subthree.LoebIdentify

/-! One choice of row types supports all the prescribed observables and the entire rooted recursion. -/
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

variable {ι κ : Type} [Countable ι] [Countable κ] (T : ι → TestArray μ)

omit [Countable κ] in
theorem simultaneous (hp : Monotone p) (ht : ∀ i, (T i).ready p)
    (hy : AEMeasurable Y (pairLaw μ)) (g : ι → Ω → ℝ)
    (hg : ∀ i, Represents (T i) Y (g i)) :
    ∀ᵐ z ∂typesLaw μ p, ∀ i,
      Integrable (g i) (kernel μ p Y z) ∧
      (∫ ω, g i ω ∂kernel μ p Y z) =
        (path μ hp).atLimit (momentCell (T i).X (T i).Y) z ∧
      Identity (path μ hp) (T i).X (T i).Y (T i).a z := by
  filter_upwards [(common_set (path μ hp) T ht).2,
    ae_all_iff.mpr fun i => identify hp hy (ht i) (hg i)] with z hz hw
  exact fun i => ⟨(hw i).1,(hw i).2,hz i⟩

theorem realization (q : κ → Level W) :
    ∃ (p : ℕ → Level W) (hp : Monotone p),
      (∀ k, ∀ᶠ n in atTop, q k ≤ p n) ∧
      (∀ j, Fits (path μ hp) (T j)) ∧
      ∀ᵐ z ∂typesLaw μ p, ∀ i,
        Identity (path μ hp) (T i).X (T i).Y (T i).a z := by
  obtain ⟨p,hp,hq,ht⟩ := universal_sequence T q
  exact ⟨p,hp,hq,common_set (path μ hp) T
    (ht p (Eventually.of_forall fun _ => le_rfl))⟩

end Subthree.Frob.Loeb
