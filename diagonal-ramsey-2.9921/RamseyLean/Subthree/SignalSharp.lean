import Subthree.SignalCut

/-! The mixed one-sided transfer estimate of section 9.
It applies without a support or integrality requirement on the labels. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Ent Weighted Coins
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f r : W → I → ℝ}
  {d : V → I → ℝ} {b B δ C D a : ℝ} {n k m : ℕ}

def smallCost (k m : ℕ) (b B δ : ℝ) := (k:ℝ)*δ*(b*(2+log (1+2/δ^2) + B*m))

def sharpCost (n k m : ℕ) (b B C D δ : ℝ) :=
  smallCost k m b B δ + (n:ℝ)⁻¹*(k * negCost b C n) + (n:ℝ)⁻¹*(m * negCost b D n)

variable (h : ProductBound μ ν L b) (hc : μ.mean (fun i => ν.mean (L i)) = 0)
  (hop : Op ν μ (Weighted.flip L) B) (hB : 0 ≤ B)
  (hf : Family μ f n k C) (hr : Family μ r n m D)
include h hc hop hB hf hr

lemma signal_positive (hδ : 0 < δ) (hd : δ ≤ 1) :
    (n:ℝ)⁻¹ * ν.mean (fun y => ∑ l, signal μ L f y l * smallPos δ (signal μ L r y l)) ≤
      smallCost k m b B δ := by
  have ht : ∀ i, ∑ l, f i l ≤ (k:ℝ)*n := by
    intro i
    simpa only [Nat.cast_mul] using hf.length i
  apply (signal_sparse h hc (by exact_mod_cast hf.power) (by exact_mod_cast hf.width)
    hf.nonneg hf.one ht hδ hd
    (fun y l => smallPos_nn δ (signal μ L r y l))
    (fun y l => smallPos_le hδ.le (signal μ L r y l))).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (positive_energy hop hB hr δ)) h.pos.le) (by positivity)

theorem signal_sharp (hδ : 0 < δ) (hd : δ ≤ 1) :
    (n:ℝ)⁻¹ * ν.mean (fun y => ∑ l, signal μ L f y l *
      (if signal μ L r y l ≤ δ then signal μ L r y l else 0)) ≤
        sharpCost n k m b B C D δ := by
  have he := ν.mean_mono (fun y => sum_le_sum (s := univ)
    (fun l _ => smallPos_mixed (signal μ L f y l) (signal μ L r y l) δ))
  simp only [sum_add_distrib,Weights.mean_add] at he
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add (signal_positive h hc hop hB hf hr hδ hd)
    (signal_negative h hf)) (signal_negative h hr)

end Subthree.Labels
