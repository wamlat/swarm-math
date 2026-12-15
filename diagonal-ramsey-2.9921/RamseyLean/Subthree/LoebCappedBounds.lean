import Subthree.LoebCappedLimit

/-! A slightly larger tilt bounds the cap error uniformly after taking limits. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable [IsProbabilityMeasure ν] {F : ℕ → Ω → ℝ} {q : ℝ}

variable {b : ℝ}

theorem cap_sandwich (hm : ∀ n, Measurable (F n))
    (hl : ∀ᵐ ω ∂ν, Tendsto (fun n => F n ω) atTop (𝓝 (X ω))) (hq : 1 < q)
    (ha : HasTransformLimit ν F t a) (hb : HasTransformLimit ν F (q*t) b) (k : ℕ) :
    a - exp (-((q-1)*k)) * b ≤ (∫ ω, cappedExp t k (X ω) ∂ν) ∧
      (∫ ω, cappedExp t k (X ω) ∂ν) ≤ a := by
  have ht := capped_converges hm hl t k
  constructor
  · rw [sub_le_iff_le_add]
    apply le_of_tendsto_of_tendsto ha.1 (ht.add (hb.1.const_mul _))
    filter_upwards [ha.2,hb.2] with n hn hn'
    unfold mgf
    rw [← integral_const_mul]
    have hp := (capped_int (ν := ν) (hm n) t k).add
      (hn'.const_mul (exp (-((q-1)*k))))
    rw [← integral_add (capped_int (ν := ν) (hm n) t k) (hn'.const_mul _)]
    exact integral_mono hn hp (fun _ => capped_tail hq _ _ _)
  apply le_of_tendsto_of_tendsto ht ha.1
  filter_upwards [ha.2] with n hn
  exact integral_mono (capped_int (hm n) _ _) hn fun _ => exp_le_exp.mpr (min_le_left _ _)

theorem identify_transform (hm : ∀ n, Measurable (F n)) (hx : Measurable X)
    (hl : ∀ᵐ ω ∂ν, Tendsto (fun n => F n ω) atTop (𝓝 (X ω))) (hq : 1 < q)
    (ha : HasTransformLimit ν F t a) (hb : HasTransformLimit ν F (q*t) b) :
    (∫⁻ ω, ENNReal.ofReal (exp (t*X ω)) ∂ν) = ENNReal.ofReal a := by
  apply tendsto_nhds_unique (uncapped_limit hx t)
  apply ENNReal.tendsto_ofReal
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hq)
  have he := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  have hs := (tendsto_const_nhds (x := a)).sub (he.mul_const b)
  rw [zero_mul,sub_zero] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hs tendsto_const_nhds
    (fun k => (cap_sandwich hm hl hq ha hb k).1)
    (fun k => (cap_sandwich hm hl hq ha hb k).2)

end Subthree.Frob.Loeb
