import Subthree.PointExpand

/-! A sequence of measurable mark cutoffs eventually sees each nonzero mark. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {f g : Space → ℝ}
open Loeb
variable {Λ : Measure Space}

structure Cover where
  keep : ℕ → Set Space
  measurable : ∀ n, MeasurableSet (keep n)
  mono : Monotone keep
  captures : ∀ y, ∀ᶠ n in atTop, y ∈ keep n

def Cover.window (C : Cover) (n : ℕ) := visible n ∩ C.keep n

lemma Cover.window_meas (C : Cover) (n : ℕ) : MeasurableSet (C.window n) :=
  (visible_meas n).inter (C.measurable n)

lemma Cover.window_mono (C : Cover) : Monotone C.window :=
  fun _ _ h => Set.inter_subset_inter (visible_mono h) (C.mono h)

lemma Cover.sees (C : Cover) {y : Space} (hy : y ≠ 0) :
    ∀ᶠ n in atTop, y ∈ C.window n := by
  obtain ⟨r,hr⟩ := Set.mem_iUnion.mp (visible_union.symm ▸ (show y ∈ ({0}:Set Space)ᶜ from hy))
  filter_upwards [eventually_ge_atTop r,C.captures y] with n h1 h2
  exact ⟨visible_mono h1 hr,h2⟩

lemma Paths.nonzero (D : Paths Ω) (P : Measure Ω) : ∀ᵐ y ∂D.intensity P, y ≠ 0 := by
  rw [ae_iff]
  simpa only [not_not,Set.ofPred_eq_eq_singleton] using D.intensity_zero P

lemma Cover.tends (C : Cover) (D : Paths Ω) (P : Measure Ω) (hf : Measurable f)
    (hi : MemLp f 2 (D.intensity P)) :
    Tendsto (fun n => eLpNorm ((C.window n).indicator f - f) 2 (D.intensity P))
      atTop (𝓝 0) :=
  cut_converges C.window_meas ((D.nonzero P).mono fun _ hy => C.sees hy) hf hi

end Subthree.Frob.Prefix
