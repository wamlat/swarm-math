import Subthree.PathMarkedEvent

/-! Measurability of ordered sums with a varying score and an arbitrary measurable value at each position. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra MeasureTheory
open scoped Topology ENNReal Classical
variable {j c : Bool} {F x y : ℝ}
open Frob.Prefix
variable {k n : ℕ} {t : ℝ} {a : Fin k → ℕ} {T : Finset (Fin k → ℕ)}

variable {Ω : Type} [MeasurableSpace Ω] {u : Ω → Bool} {v : Ω → ℝ}
  {L : Ω → Bool → ℕ → ℝ}

lemma Reading.one_meas (z : Reading) (j : Bool) (t F : ℝ) (a : Fin k → ℕ)
    (hu : Measurable u) (hv : Measurable v) (hl : ∀ j n, Measurable (fun x => L x j n)) :
    Measurable (fun x => z.eval j F (u x) (choiceScore j t (v x) (L x) a)) :=
  z.meas _ _ hu (hv.sub (Finset.measurable_sum (f := fun i x =>
    L x j (a i) + t * L x (!j) (a i)) univ fun _ _ =>
      (hl _ _).add (measurable_const.mul (hl _ _))))

lemma Reading.marked_meas (z : Reading) (j : Bool) (t F : ℝ)
    (hu : Measurable u) (hv : Measurable v) (hl : ∀ j n, Measurable (fun x => L x j n))
    {T : Ω → Finset (Fin k → ℕ)} (ht : ∀ s, MeasurableSet {x | T x = s}) :
    Measurable (fun x => z.total j t F (u x) (v x) (L x) (T x)) := by
  apply measurable_by_cases ht (f := fun s x => z.total j t F (u x) (v x) (L x) s)
  intro s
  exact Finset.measurable_sum _ fun a _ => z.one_meas j t F a hu hv hl

end Subthree.Run
