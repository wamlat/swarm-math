import Subthree.RunReadingMeas

/-! Pair the outcome with a countable family of additional real observations before evaluating a reading. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra MeasureTheory
open scoped Topology ENNReal Classical
variable {j c : Bool} {F x y : ℝ}
open Frob.Prefix
variable {k n : ℕ} {t : ℝ} {a : Fin k → ℕ} {T : Finset (Fin k → ℕ)}

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {ρ : Measure Ξ}
  {u : Ω → Bool} {v : Ω → ℝ} {V : Paths Ω}

lemma Reading.with_data (z : Reading) (j : Bool) (t F : ℝ) (q : ℕ) (D : Paths Ω)
    {B : Set (Fin k → Space)} (hb : MeasurableSet B)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x : Ω × (Bool → ℕ → ℝ) =>
      z.total j t F (u x.1) (v x.1) x.2 (D.marked q B x.1)) := by
  refine z.marked_meas j t F (hu.comp measurable_fst) (hv.comp measurable_fst)
    (L := Prod.snd) ?_ ?_
  · exact fun b l => (measurable_pi_apply l).comp ((measurable_pi_apply b).comp measurable_snd)
  exact fun s => measurable_fst (D.marked_event q hb s)

set_option maxHeartbeats 700000 in
lemma Reading.ae_total (z : Reading) (j : Bool) (t F : ℝ) (q : ℕ) (D : Paths Ω)
    {B : Set (Fin k → Space)} (hb : MeasurableSet B)
    (hu : Measurable u) (hv : Measurable v) {Y : Ξ → Ω} (hy : AEMeasurable Y ρ)
    {L : Bool → Ξ → ℕ → ℝ} (hl : ∀ j l, AEMeasurable (fun x => L j x l) ρ) :
    AEMeasurable (fun x => z.total j t F (u (Y x)) (v (Y x))
      (fun b => L b x) (D.marked q B (Y x))) ρ := by
  have hp : AEMeasurable (fun x b => L b x) ρ :=
    AEMeasurable.of_eval (f := fun x b => L b x) fun b =>
      AEMeasurable.of_eval (f := L b) (hl b)
  have hh := (z.with_data j t F q D hb hu hv).comp_aemeasurable (hy.prodMk hp)
  exact hh

end Subthree.Run
