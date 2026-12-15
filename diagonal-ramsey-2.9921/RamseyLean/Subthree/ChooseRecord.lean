import Subthree.OneRecord

/-! Select the smaller variance, the band containing it, and the
corresponding signed test. The record condition itself is independent
of the sample distribution. -/
noncomputable section
namespace Subthree.Marginal
open Real MeasureTheory Compare
open scoped ENNReal
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {a : Ramsey.Model Ω M} {b : Budget}

open Poisson

def TwoRecord (a : Ramsey.Model Ω M) : Prop :=
  (∀ j, Fee a j 5) ∧
  ∀ (i : Band) (j : Bool), ∃ b, Certificate a b ∧
    ∃ r ∈ pairs, r.band = i ∧ r.Matches j b

def Covered (a : Ramsey.Model Ω M) := OneRecord a ∨ TwoRecord a

variable [IsProbabilityMeasure μ]

lemma PairRow.lower (r : PairRow) (hf : r.Valid) (j : Bool) (hm : r.Matches j b)
    (d : Laws a μ) (h : Prices a μ)
    (hi : V (marginal a μ (!j)) ≤ V (marginal a μ j)) (h₁ : V (marginal a μ j) ≤ 5)
    (h₂ : r.band.L ≤ V (marginal a μ (!j))) (h₃ : V (marginal a μ (!j)) ≤ r.band.U) :
    b.Lower a μ := by
  let _ := marginal_prob (μ := μ) a j
  let _ := marginal_prob (μ := μ) a (!j)
  unfold Budget.Lower
  rw [r.orient j hm]
  exact lt_of_le_of_lt (ENNReal.ofReal_mono hm.1)
    (hf _ _ (d j) (d (!j)) (h₂.trans hi) h₁ h₂ h₃ (d.unit h j)
      (r.band.scale (d (!j)) h₃ (d.unit h (!j))))

theorem TwoRecord.lower (o : TwoRecord a) (fourier : FourierBounds)
    (d : Laws a μ) (h : Prices a μ) : ∃ b, Certificate a b ∧ b.Lower a μ := by
  obtain ⟨fees,cover⟩ := o
  have hv (j : Bool) := (fees j).bound d h
  have order : ∃ j : Bool, V (marginal a μ (!j)) ≤ V (marginal a μ j) := by
    rcases le_total (V (marginal a μ false)) (V (marginal a μ true)) with hh|hh
    · exact ⟨true,hh⟩
    · exact ⟨false,hh⟩
  obtain ⟨j,hj⟩ := order
  obtain ⟨i,hl,hu⟩ := Band.cover (V_nonneg _) (hv (!j))
  obtain ⟨b,hb,r,hr,rfl,hm⟩ := cover i j
  exact ⟨b,hb,r.lower (fourier.pair r hr) j hm d h hj (hv j) hl hu⟩

theorem Covered.lower (o : Covered a) (fourier : FourierBounds)
    (d : Laws a μ) (h : Prices a μ) : ∃ b, Certificate a b ∧ b.Lower a μ := by
  rcases o with h₁|h₂
  · exact h₁.lower fourier d h
  · exact h₂.lower fourier d h

end Subthree.Marginal
