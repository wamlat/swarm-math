import Subthree.LoebBlockDerivative

/-! The determinant identity for the Gaussian Laplace transform is sufficient for the interpolation and the finite correlation inequality. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {H : J → Ω → ℝ}
  {P : J → ExpSum} {t z : J → ℝ} {s : Finset J}
open _root_.Matrix
variable {M N : Matrix J J ℝ} {p : J → Bool} {u v : ℝ}

def SquareDet :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {J : Type} [Fintype J] [DecidableEq J] {H : J → Ω → ℝ},
    Family ν H → ∀ t : J → ℝ, 0 ≤ t →
      laplaceSq ν H t ^ 2 *
        (1 + Matrix.diagonal t * ((2:ℝ) • gram ν H)).det = 1

variable {K : Type} [Fintype K] {G : K → Ω → ℝ}

theorem SquareDet.sweep_path [IsProbabilityMeasure ν] (hd : SquareDet)
    (h : Family ν (Sum.elim H G)) :
    Interpolates (ν.prod ν) (sweep H G)
      (minorPath (flag J K) ((2:ℝ) • gram ν (Sum.elim H G))) := by
  refine ⟨fun u _ => (family_sweep h u).meas,minor_differentiable _ _,
    minor_decreases _ (h.gram_pos.smul (by norm_num : (0:ℝ) ≤ 2)),?_⟩
  intro u hu t ht
  have he := hd (family_sweep h u) t ht
  rw [gram_sweep h hu,← attenuate_smul,det_rates] at he
  exact he

theorem SquareDet.correlation (hd : SquareDet) : ExpCorrelation := by
  apply correlation_of_sweep
  intro Ω _ ν _ A B _ _ X Y h
  exact ⟨_,hd.sweep_path h⟩

theorem SquareDet.squares (hd : SquareDet) : SquareCorrelation :=
  ExpCorrelation.squares hd.correlation

end Subthree.Frob.Loeb
