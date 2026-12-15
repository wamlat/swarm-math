import Subthree.LoebFinitePair

/-! Independence of the Gaussian pair from the finite quadratic pairs and their limits. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
open Compare
variable {Z : Bool → Ω → ℝ} {Q : Ω → Plane}

variable [IsProbabilityMeasure ν]

theorem SquarePair.independent (D : SquarePair ν Z) : IndepFun (coords Z) D.pair ν := by
  have hz : ∀ j k, (∫ ω, D.H (D.u j) ω * D.H (Sum.elim D.s D.t k) ω ∂ν) = 0 := by
    intro j k
    rw [D.read]
    cases k with
    | inl i => exact D.left j i
    | inr i => exact D.right j i
  have hm : Measurable (fun v : Bool → ℝ => (v true,v false)) := by fun_prop
  have he : (fun v : Bool → ℝ => (v true,v false)) ∘ block D.H D.u = coords Z := by
    funext ω
    simp only [Function.comp_apply,block,D.read,coords]
  have hi := (D.family.indep_blocks hz).comp hm D.decode_meas
  rw [he] at hi
  exact hi

def QuadraticLimit (ν : Measure Ω) (Z : Bool → Ω → ℝ) (Q : Ω → Plane) :=
  ∃ D : ℕ → SquarePair ν Z, TendstoInMeasure ν (fun n => (D n).pair) atTop Q

theorem QuadraticLimit.independent (h : QuadraticLimit ν Z Q) (hz : ∀ j, Measurable (Z j))
    (hq : Measurable Q) : IndepFun (coords Z) Q ν := by
  obtain ⟨D,ht⟩ := h
  exact indep_fixed_limit (show Measurable (coords Z) from (hz true).prodMk (hz false)) hq
    (fun n => (D n).pair_meas) ht fun n => (D n).independent

end Subthree.Frob.Loeb
