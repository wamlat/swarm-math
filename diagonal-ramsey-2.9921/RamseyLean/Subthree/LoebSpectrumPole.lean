import Subthree.LoebAtomPole

/-! Recover the infinite exponential integral beyond each positive pole and assemble the spectral law. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem MatchesSpectrum.pole (h : MatchesSpectrum μ V c) (hb : AtomBound V c)
    (ht : 0 < t) {i : ℕ} (hi : 1 < c i*t) : extendedMgf μ t = ∞ := by
  have hp := hi.trans_le (mul_le_mul_of_nonneg_right (hb.sorted (Nat.zero_le i)) ht.le)
  have hc : 0 < c 0 := pos_of_mul_pos_left (zero_lt_one.trans hp) ht.le
  by_contra hn
  have hf : 1 + extendedMgf μ t ≠ ∞ := ENNReal.add_ne_top.mpr ⟨by simp,hn⟩
  obtain ⟨s,hs,hst,h₁,h₂⟩ := near_pole hc hp
    (ENNReal.toReal_nonneg (a := 1 + extendedMgf μ t))
  have he := smaller_mgf (μ := μ) hs.le hst.le
  have hh : extendedMgf μ s = ENNReal.ofReal (exp (logValue V c s)) := h _ h₁
  rw [hh,ENNReal.ofReal_le_iff_le_toReal hf] at he
  linarith [hb.log_lower h₁,Real.add_one_le_exp (logValue V c s)]

def spectrum (h : MatchesSpectrum μ (Marginal.V μ) c) (hb : AtomBound (Marginal.V μ) c)
    (hi : Integrable (fun x => x) μ) (hz : (∫ x, x ∂μ) = 0)
    (hs : Integrable (fun x => x^2) μ) : Marginal.Spectrum μ where
  g := diffuseVariance (Marginal.V μ) c
  c := c
  hg := hb.diffuse_nn
  hc := hb.nonneg
  int := hi
  zero := hz
  sq := hs
  total := hb.account
  transform t _ ht := by
    obtain ⟨z,hz',he⟩ := hb.decomposition t
    exact ⟨z,hz',by rw [h t (ht 0),he]⟩
  pole _ ht _ _ hp := h.pole hb ht hp

end Subthree.Frob.Loeb
