import Subthree.RunAllCentered

/-! From closed lower rays to all lower sets by continuity from below. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory Compare
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {f g : ℝ → ℝ≥0∞} {X Y : Ω → ℝ} {d : ℝ}
open Set
variable {S T : Set ℝ}

def Lower (ν : Measure Ω) (X Y : Ω → ℝ) :=
  ∀ a b : ℝ, ν {ω | X ω ≤ a} * ν {ω | Y ω ≤ b} ≤ ν {ω | X ω ≤ a ∧ Y ω ≤ b}

theorem lower_iSup (ν : Measure Ω) (X : Ω → ℝ) (hs : IsLowerSet S) :
    ν (X ⁻¹' S) = ⨆ a : S, ν {ω | X ω ≤ a.val} := by
  let _ : S.OrdConnected := hs.ordConnected
  have hm : Monotone (fun a : S => {ω | X ω ≤ a.val}) :=
    fun a b hab ω h => (show X ω ≤ a.val from h).trans (show a.val ≤ b.val from hab)
  rw [← hm.measure_iUnion]
  apply congrArg ν
  ext ω
  exact ⟨fun hx => mem_iUnion.mpr ⟨⟨X ω,hx⟩,le_refl (X ω)⟩,fun hx => by
    obtain ⟨a,ha⟩ := mem_iUnion.mp hx
    exact hs ha a.property⟩

theorem Lower.lower (h : Lower ν X Y) (hs : IsLowerSet S) (ht : IsLowerSet T) :
    ν (X ⁻¹' S) * ν (Y ⁻¹' T) ≤ ν ((X ⁻¹' S) ∩ (Y ⁻¹' T)) := by
  rw [lower_iSup ν X hs,lower_iSup ν Y ht,ENNReal.iSup_mul]
  refine iSup_le fun a => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun b => (h a.val b.val).trans (measure_mono ?_)
  exact fun _ hw => ⟨hs hw.1 a.property,ht hw.2 b.property⟩

end Subthree.Frob.Loeb
