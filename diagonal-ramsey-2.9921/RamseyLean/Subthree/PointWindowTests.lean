import Subthree.PointOrdered

/-! The ordered tests use fixed mark codes, the original sample and the same conditional counting measure. -/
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

def Paths.trialWindow (C : Cover) (φ : ℕ → ℕ)
    (l : ℕ) (hp : ∀ᵐ x ∂ρ, D.Law (K x)) (hc : ∀ᵐ x ∂ρ, Centered (K x) a j t)
    (hr : ∀ᵐ x ∂ρ, D.Removes (K x) a (φ l) (C.keep (φ l)) j t k) :
    Approximation.Window ρ (fun x => K x) a (fun x => D.rate (K x)) (D.lists C φ)
      (fun n => C.window (φ n)) j t k l where
  H := tupleCodes k
  κ x := D.joint (φ l) (C.keep (φ l)) k (K x)
  measurable := (D.joint_meas (φ l) (C.measurable _) k).comp K.measurable
  laws := by
    filter_upwards [hp,hc,hr] with x hx hz he
    exact ⟨D.joint_list C φ k l (K x),hz.1,hz.2,hx.split he⟩

end Subthree.Frob.Prefix
