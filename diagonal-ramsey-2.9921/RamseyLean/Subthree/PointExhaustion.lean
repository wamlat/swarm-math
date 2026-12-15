import Subthree.PointBounded

/-! A single choice of windows exhausts both residuals and preserves the same tuple lists on all fibres. -/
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
open ProbabilityTheory
variable {ρ : Measure Ξ} {K : Kernel Ξ Ω} [IsMarkovKernel K]
  {Y : Ω → ℝ} {b : Bool → Space → ℝ} {Z : Bool → Ω → ℝ}

def Paths.lists (D : Paths Ω) (C : Cover) (φ : ℕ → ℕ) : Ramsey.Model.Lists Ω Space :=
  fun k n => D.tuples (φ n) (C.keep (φ n)) k

def Paths.Law.series (hp : D.Law P) (C : Cover) (φ : ℕ → ℕ) (n : ℕ) :=
  hp.window (φ n) (C.measurable (φ n))

lemma Paths.Law.series_intensity (hp : D.Law P) (C : Cover) (φ : ℕ → ℕ) (n : ℕ) :
    (hp.series C φ n).intensity = (D.rate P).restrict (C.window (φ n)) := by
  rw [hp.rate_eq]
  rfl

lemma Paths.Law.series_perm (hp : D.Law P) (C : Cover) (φ : ℕ → ℕ) (n k : ℕ) (ω : Ω) :
    (D.lists C φ k n ω).Perm (((hp.series C φ n).points ω).tuples k) :=
  D.perm _ _ _ _

theorem Paths.exhaustion [IsFiniteMeasure ρ] (K : Kernel Ξ Ω) [IsMarkovKernel K]
    (a : Ramsey.Model Ω Space)
    (h : ∀ᵐ x ∂ρ, D.Law (K x) ∧ ∀ j, Represents D (K x) (a.residual j) (a.jump j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂ρ, ∃ hp : D.Law (K x),
      Poisson.Exhausts (hp.series (capped a) φ) a (K x) := by
  obtain ⟨φ,hφ,he⟩ := D.common K (capped a) a.jumpMeas a.resMeas h
  refine ⟨φ,hφ,?_⟩
  filter_upwards [h,he] with x hp hx
  refine ⟨hp.1,?_⟩
  filter_upwards [hx] with ω hw
  intro j
  simp only [Paths.Law.series,hp.1.capped_error]
  simpa only [sub_self] using (tendsto_const_nhds (x := a.residual j ω)).sub (hw j)

end Subthree.Frob.Prefix
