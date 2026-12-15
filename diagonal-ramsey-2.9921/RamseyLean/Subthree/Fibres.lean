import Subthree.Unmarked
import Subthree.Local
import Subthree.Bridge

/-! On one fibre keep all finite-window prices, including general
nonnegative functions of the selected tuple. The colour is fixed
before the fibre or the order of a tuple is selected. -/
noncomputable section
namespace Subthree
open Ramsey Real Filter MeasureTheory Compare Poisson
open scoped ENNReal

variable {s : Setting} {P : Plan s} {r : Run P}

namespace Lift
variable (L : Lift r)

/-- Point configurations and independence. The intensity and the
lists must be the ones in the original graph transfer. -/
structure Noise (u : L.U) where
  B : ℕ → Window L.Ω L.M
  intensity : ∀ n, (B n).intensity = (L.Λ u).restrict (L.windows n)
  enumerate : ∀ n k w, (L.lists k n w).Perm (((B n).points w).tuples k)
  bounded : ∀ n, Local (B n) L.a
  free : ∀ n, Free (B n) (L.law u) L.a
  limit : Exhausts B L.a (L.law u)

def Counted (u : L.U) : Prop :=
  ∀ n, Counts (L.law u) (fun k => L.lists k n) ((L.Λ u).restrict (L.windows n))

def Priced (u : L.U) : Prop :=
  ∀ n j (t : Ratio) k, PriceOn (L.a.ordered j t.val k) L.a.colour (L.law u)
    (L.lists k n) (Measure.pi (fun _ : Fin k => (L.Λ u).restrict (L.windows n)))

lemma counted (E : L.Extracted) : ∀ᵐ u ∂L.ρ, IsProbabilityMeasure (L.law u) → L.Counted u := by
  have tests : ∀ᵐ u ∂L.ρ, ∀ n k, IsProbabilityMeasure (L.law u) →
      ∀ H : (Fin k → L.M) → ℝ≥0∞, Measurable H →
        (∫⁻ x, Tally (L.lists k n) H x ∂L.law u) =
        ∫⁻ y, H y ∂Measure.pi (fun _ : Fin k => (L.Λ u).restrict (L.windows n)) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => ?_
    obtain ⟨_,κ,_,h⟩ := E.input.deleted true ⟨0,le_rfl,zero_lt_one⟩ k n
    filter_upwards [h] with u hu
    obtain ⟨hat,_,_,d,hk,hd⟩ := hu
    intro prob H hm
    let _ := prob
    have he := d.projection
    rw [hk,hd] at he
    rw [← he, lintegral_map hm measurable_snd]
    exact (hat (fun p => H p.2) (hm.comp measurable_snd)).symm
  exact tests.mono fun u hu hp n k => hu n k hp

lemma priced (E : L.Extracted) : ∀ᵐ u ∂L.ρ, L.Priced u := by
  let : IsProbabilityMeasure L.ρ := L.prob
  exact ae_all_iff.mpr fun n => ae_all_iff.mpr fun j => ae_all_iff.mpr fun t =>
    ae_all_iff.mpr fun k => (E.input.deleted j t k n).ae

/-- The ordinary prices are separated from the mark prices before
choosing the type, so all of them use the same conditional law. -/
theorem select_windows (E : L.Extracted) (N : ∀ᵐ u ∂L.ρ, Nonempty (L.Noise u)) :
    ∃ u, L.OnFibre u ∧ (∀ j (t : Ratio), L.a.Ordinary (L.law u) (.single j t.val)) ∧
      ∃ d : L.Noise u, ∀ n, Background (d.B n) L.a (L.law u) ∧
        ∀ j, Available (L.law u) (d.B n) L.a j := by
  let : IsProbabilityMeasure L.ρ := L.prob
  let : ∀ u, SigmaFinite (L.Λ u) := L.sig
  obtain ⟨u,⟨⟨hr,ha⟩,⟨d⟩,hc,hw⟩,hz,hp,_,hs⟩ := graph_to_law E.input L.gram
    E.integrable E.covariance (E.properties.and (N.and ((L.counted E).and (L.priced E))))
  let _ := hp
  refine ⟨u,⟨hr,hz,hp,ha hz⟩,fun j t => (hs j t).2.1,d,fun n => ⟨?_,?_⟩⟩
  · apply (d.free n).background _ (d.enumerate n)
    rw [d.intensity n]
    exact hc hp n
  · intro j t
    refine ⟨(d.B n).price_of_perm (L.law u) L.a j t.val ?_ (d.enumerate n),(hs j t).1⟩
    rw [d.intensity n]
    exact hw n j t

end Lift
end Subthree
