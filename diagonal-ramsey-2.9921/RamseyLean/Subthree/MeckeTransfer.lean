import Subthree.MeckeRecover

/-! Transport joint tests of the configuration and the two represented scores through insertion. -/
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

variable {U : Type} [MeasurableSpace U] {Z : Bool → Ω → ℝ} {b : Bool → Space → ℝ}

def shifted (Z : Bool → Ω → ℝ) (b : Bool → Space → ℝ)
    (z : Ω × (Fin k → Space)) (j : Bool) := Z j z.1 + ∑ i, b j (z.2 i)

theorem Paths.Law.transport (hp : D.Law P) (hg : Measurable G) (hi : D.Independent P G)
    (hb : ∀ j, Represents D P (Z j) (b j)) (r k : ℕ) (hs : MeasurableSet S)
    {F : View Ξ k × (Bool → ℝ) → U} (hf : Measurable F) :
    (D.joint r S k P).map (fun z => F (D.original G z,fun j => Z j z.1)) =
      (P.prod (D.drawOn r S k P)).map (fun z => F (D.inserted G z,shifted Z b z)) := by
  choose t ht using fun j => (hb j).recovery hp
  let H : View Ξ k → U := fun x => F (x,fun j => x.recover (D.intensity P) (t j) (b j))
  have hm : Measurable H := hf.comp (measurable_id'.prodMk (Measurable.of_eval fun j =>
    View.recover_meas _ _ (hb j).meas))
  have he := congrArg (Measure.map H) (hp.mecke_on hg hi r k hs)
  rw [Measure.map_map hm (D.original_meas hg),Measure.map_map hm (D.inserted_meas hg)] at he
  refine Eq.trans (Measure.map_congr ?_) (he.trans (Measure.map_congr ?_))
  · filter_upwards [ae_all_iff.mpr (fun j => (ht j).original G r k hs)] with z hz
    exact congrArg (fun v => F (D.original G z,v)) (funext fun j => (hz j).symm)
  filter_upwards [ae_all_iff.mpr (fun j => (ht j).inserted hp G r k hs)] with z hz
  exact congrArg (fun v => F (D.inserted G z,v)) (funext hz)

end Subthree.Frob.Prefix
