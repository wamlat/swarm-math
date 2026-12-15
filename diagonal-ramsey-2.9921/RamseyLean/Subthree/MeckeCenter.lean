import Subthree.MeckeNull

/-! An increasing sequence of unrestricted prefixes recovers any represented compensated score. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}
variable {f g : Space → ℝ} {y : Fin k → Space}
variable [IsProbabilityMeasure P] {Y : Ω → ℝ} {φ : ℕ → ℕ}

def fullCover : Cover where
  keep _ := Set.univ
  measurable _ := MeasurableSet.univ
  mono _ _ _ := Set.Subset.rfl
  captures _ := Eventually.of_forall fun _ => Set.mem_univ _

def Recovery (D : Paths Ω) (P : Measure Ω) (Y : Ω → ℝ) (f : Space → ℝ) (φ : ℕ → ℕ) :=
  StrictMono φ ∧ ∀ᵐ ω ∂P, Tendsto (fun i => D.center P (φ i) Set.univ f ω) atTop (𝓝 (Y ω))

lemma Represents.recovery (h : Represents D P Y f) (hp : D.Law P) :
    ∃ φ, Recovery D P Y f φ :=
  (h.in_measure hp fullCover).exists_seq_tendsto_ae

def View.center (Λ : Measure Space) (r : ℕ) (f : Space → ℝ) (x : View Ξ k) :=
  x.total r f - ∫ y in visible r ∩ Set.univ, f y ∂Λ

lemma View.center_meas (Λ : Measure Space) (r : ℕ) (hf : Measurable f) :
    Measurable (center (Ξ := Ξ) (k := k) Λ r f) :=
  (total_meas r hf).sub measurable_const

def View.recover (Λ : Measure Space) (φ : ℕ → ℕ) (f : Space → ℝ) : View Ξ k → ℝ :=
  finalValue fun n => center Λ (φ n) f

lemma View.recover_meas (Λ : Measure Space) (φ : ℕ → ℕ) (hf : Measurable f) :
    Measurable (recover (Ξ := Ξ) (k := k) Λ φ f) :=
  finalValue_meas fun n => center_meas Λ (φ n) hf

end Subthree.Frob.Prefix
