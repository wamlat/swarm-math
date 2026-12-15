import Subthree.PointIsometry

/-! Square integrable functions vanishing outside a fixed prefix, with ordinary first moments as well. -/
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

structure Supported (Λ : Measure Space) (r : ℕ) (f : Space → ℝ) : Prop where
  meas : Measurable f
  vanishes : ∀ y ∉ visible r, f y = 0
  integrable : Integrable f Λ
  lp : MemLp f 2 Λ

lemma Supported.mono (hf : Supported Λ r f) (h : r ≤ s) : Supported Λ s f :=
  ⟨hf.meas,fun y hy => hf.vanishes y (fun ht => hy (visible_mono h ht)),hf.integrable,hf.lp⟩

lemma Supported.sub (hf : Supported Λ r f) (hg : Supported Λ r g) : Supported Λ r (f - g) := by
  refine ⟨hf.meas.sub hg.meas,?_,hf.integrable.sub hg.integrable,hf.lp.sub hg.lp⟩
  exact fun y hy => by rw [Pi.sub_apply,hf.vanishes y hy,hg.vanishes y hy,sub_zero]

lemma Supported.square (hf : Supported Λ r f) :
    Integrable (fun y => f y ^ 2) Λ :=
  (memLp_two_iff_integrable_sq hf.meas.aestronglyMeasurable).mp hf.lp

lemma Supported.integral (hf : Supported Λ r f) :
    ∫ y in visible r, f y ∂Λ = ∫ y, f y ∂Λ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero hf.vanishes

lemma Supported.second (hf : Supported Λ r f) :
    ∫ y in visible r, f y ^ 2 ∂Λ = Loeb.second Λ f :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [hf.vanishes y hy]; norm_num

end Subthree.Frob.Prefix
