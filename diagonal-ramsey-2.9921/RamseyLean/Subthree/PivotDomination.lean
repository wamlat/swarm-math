import Subthree.PivotUniform

/-! The two signs give an absolute exponential moment for every positive semidefinite kernel below the overlap. -/
noncomputable section
namespace Subthree.Weighted
open Overlaps Real Filter Finset Ent Observe Frob.Coupling
open scoped Topology
namespace Pivot
variable {W V U : Type} [Fintype W] [Fintype V] [Fintype U]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {n r u δ c t D a b : ℝ} {k : ℕ} {w : V → ℝ}

open Frob.Residual

theorem compare (σ : Weights W) {S : W → W → ℝ} (hr : 0 < r)
    (hs : Gram S) (hd : (_root_.Matrix.of (gram ν L r) - _root_.Matrix.of S).PosSemidef)
    (hc : 0 < c) (ht : 0 < t) :
    σ.avg (fun i j => exp (c/4*t * |S i j|)) ≤
      mgf σ ν L r c t + mgf σ ν L r c (-t) := by
  have ha : 0 ≤ c/4*t := by positivity
  apply (σ.avg_mono (fun i j => (cosh_sandwich ha (S i j)).1)).trans
  rw [Weights.avg_scale]
  apply (mul_le_mul_of_nonneg_left (cosh_compare σ (psd ν L hr) hs hd (c/4*t))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [← Weights.avg_scale,mgf,mgf,← Weights.avg_add]
  apply congrArg σ.avg
  funext i j
  rw [Real.cosh_eq,neg_mul,mul_neg,← mul_assoc]
  ring

def exponent (u δ c : ℝ) := c/4 * rate u δ c
def limit (u δ : ℝ) := 2 * (base u δ + 1)

theorem uniform_abs (hC : 0 < C u δ) (hc : 0 < c) (hr : 0 < rate u δ c) (D : ℝ) :
    ∀ᶠ r : ℝ in atTop, ∀ {W V : Type} [Fintype W] [Fintype V]
      {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ} {n : ℝ} {S : W → W → ℝ},
      Input μ ν L n r u δ c → Density σ μ D → Gram S →
      (_root_.Matrix.of (gram ν L r) - _root_.Matrix.of S).PosSemidef →
      σ.avg (fun i j => exp (exponent u δ c * |S i j|)) ≤ limit u δ := by
  have hp : safe u δ c (rate u δ c) := by
    rw [safe,abs_of_pos hr]
    refine ⟨min_le_left _ _,le_of_eq ?_⟩
    field_simp
  have hm : safe u δ c (-rate u δ c) := by simpa only [safe,abs_neg] using hp
  have ha : base u δ < base u δ + 1 := by linarith
  filter_upwards [uniform hC hp D ha,uniform hC hm D ha] with r h1 h2
  intro W V _ _ μ σ ν L n S h d hs hd
  apply (compare σ (h.power.trans_le h.low) hs hd hc hr).trans
  rw [limit,two_mul]
  exact add_le_add (h1 h d).le (h2 h d).le

end Pivot
end Subthree.Weighted

