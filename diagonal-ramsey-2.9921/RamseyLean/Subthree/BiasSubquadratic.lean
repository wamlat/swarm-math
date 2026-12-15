import Subthree.BiasQuadratic

/-! A nonnegative quadratic with arbitrarily small quadratic upper growth is constant. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}

def Small (f : ℝ → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t, f t ≤ C + ε*t^2

lemma bounded_square {C : ℝ} (he : ∀ t : ℝ, c*t^2 ≤ C) : c ≤ 0 := by
  by_contra! h
  obtain ⟨t,ht⟩ := exists_gt (max 1 (C/c))
  have hh := (div_lt_iff₀ h).mp ((le_max_right _ _).trans_lt ht)
  have ht' : 1 < t := (le_max_left _ _).trans_lt ht
  have hl := mul_le_mul_of_nonneg_left (show t ≤ t^2 by nlinarith) h.le
  exact (he t).not_gt (hh.trans_le (by simpa only [mul_comm t c] using hl))

theorem QuadForm.rigid (hf : QuadForm f) (hn : ∀ t, 0 ≤ f t) (hs : Small f) : Flat f := by
  obtain ⟨a,b,c,he⟩ := hf
  have hc : c = 0 := by
    apply le_antisymm
    · by_contra! hp
      obtain ⟨C,hC⟩ := hs (c/2) (half_pos hp)
      have hx : c ≤ 0 := bounded_square (C := 2*C-2*a) (fun t => by
        have h := hC t
        have h' := hC (-t)
        rw [he] at h h'
        nlinarith)
      exact hp.not_ge hx
    apply neg_nonpos.mp
    exact bounded_square (C := a) (fun t => by
      have h := hn t
      have h' := hn (-t)
      rw [he] at h h'
      nlinarith)
  have hb : b = 0 := by
    by_contra hh
    have h := hn ((-a-1)/b)
    rw [he,hc,zero_mul,mul_div_cancel₀ _ hh] at h
    linarith
  intro t
  simp [he,hc,hb]

end Subthree.Frob.Loeb.Bias
