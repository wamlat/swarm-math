import Subthree.LoebNormalAtoms

/-! Select any finite block orthogonal to a Gaussian coordinate and recover the finite spectral law of the resulting score. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
  [Fintype A] [Fintype B] {s : A → J} {t : B → J}

theorem shifted_block [IsProbabilityMeasure ν] {i : J} (h : Family ν H)
    (ho : ∀ j, (∫ ω, H i ω * H (s j) ω ∂ν) = 0) :
    Nonempty (FiniteAtoms ν (H i + centeredSquares ν (fun j => H (s j))) A) := by
  apply shifted_squares (h.coordinate i) (h.meas i) (h.lp i) (h.take s)
  have hi := h.indep_blocks (s := fun _ : Unit => i) (t := s) fun _ => ho
  let c := ∫ z, squareSum (fun j => H (s j)) z ∂ν
  have hm : Measurable (fun v : A → ℝ => (∑ j, v j ^ 2) - c) := by fun_prop
  exact hi.comp (measurable_pi_apply ()) hm

variable {Z : Bool → Ω → ℝ}

theorem SquarePair.marginals [IsProbabilityMeasure ν] (D : SquarePair ν Z) :
    Nonempty (FiniteAtoms ν (Z true + centeredSquares ν (fun i => D.H (D.s i))) D.A) ∧
    Nonempty (FiniteAtoms ν (Z false + centeredSquares ν (fun i => D.H (D.t i))) D.B) := by
  rw [← D.read true,← D.read false]
  exact ⟨shifted_block D.family (by rw [D.read]; exact D.left true),
    shifted_block D.family (by rw [D.read]; exact D.right false)⟩

end Subthree.Frob.Loeb
