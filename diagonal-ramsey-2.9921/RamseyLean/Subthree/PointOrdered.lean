import Subthree.PointCodeRing

/-! The ordered trial on any selected window has the required split once its score satisfies the removal identity. -/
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
open Ramsey
variable {a : Ramsey.Model Ω Space} {j : Bool} {t : ℝ}

def Paths.Removes (D : Paths Ω) (P : Measure Ω) (a : Ramsey.Model Ω Space)
    (r : ℕ) (S : Set Space) (j : Bool) (t : ℝ) (k : ℕ) :=
  Removal (a.ordered j t k) P (D.joint r S k P)
    (Measure.pi fun _ : Fin k => (D.intensity P).restrict (visible r ∩ S))

theorem Paths.Law.split [IsProbabilityMeasure P] (hp : D.Law P)
    (hr : D.Removes P a r S j t k) :
    ∃ d : Ramsey.Split (a.ordered j t k) P (D.joint r S k P), d.k = k ∧
      ENNReal.ofReal d.rate ^ k • d.m =
        Measure.pi (fun _ : Fin k => (D.rate P).restrict (visible r ∩ S)) := by
  have := hp.restrict_finite r S
  obtain ⟨m,hm,he⟩ := tuple_factor ((D.intensity P).restrict (visible r ∩ S)) k
  rw [hp.rate_eq]
  exact Removal.split hr measureReal_nonneg hm he

def Centered (P : Measure Ω) (a : Ramsey.Model Ω Space) (j : Bool) (t : ℝ) :=
  Integrable (a.score (.deleted j t)) P ∧ (∫ ω, a.score (.deleted j t) ω ∂P) = 0

end Subthree.Frob.Prefix
