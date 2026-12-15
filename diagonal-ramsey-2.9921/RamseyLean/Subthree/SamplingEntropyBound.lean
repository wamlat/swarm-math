import Subthree.WitnessMassA

/-! Uniform absolute bounds for the entropy integrand, including zero. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

variable {W Y : Type} [Fintype W] [Fintype Y]
  {η : Weights W} {ν : Weights Y} {A : W → Y → ℝ} {T : V → W → Y → ℝ}
  {law : Weights (Fin (k*m) → V)} {r s : Fin k}

variable {L X : W → Y → ℝ} {p f : W → ℝ} {g : Y → ℝ}
  {γ : Weights Y} {w : V → W → ℝ} {H : V → Y → ℝ} {B C : ℝ}

lemma xlog_range {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) B) :
    |Ent.xlog x| ≤ 1+B^2 := by
  have ha := Ent.xlog_line hx.1 0
  have hb := Ent.xlog_parabola hx.1 0
  simp only [zero_mul,exp_zero,neg_zero,one_mul] at ha hb
  exact abs_le.mpr ⟨by linarith only [ha,hx.1,sq_nonneg B],
    by linarith only [hb,pow_le_pow_left₀ hx.1 hx.2 2]⟩

lemma xlog_unit {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |Ent.xlog x| ≤ 1 := by
  have ha := Ent.xlog_line hx.1 0
  have hb := Ent.xlog_parabola hx.1 0
  simp only [zero_mul,exp_zero,neg_zero,one_mul] at ha hb
  exact abs_le.mpr ⟨by linarith only [ha,hx.1],
    by linarith only [hb,pow_le_pow_left₀ hx.1 hx.2 2]⟩


end Sampling

end Subthree
