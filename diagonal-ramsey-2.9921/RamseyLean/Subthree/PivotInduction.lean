import Subthree.PivotFresh

/-! A common induction for the three squared errors in the column product. -/
noncomputable section
namespace Subthree.Weighted
open Overlaps Real Filter Finset Ent Observe Frob.Coupling
open scoped Topology
namespace Pivot
variable {W V U : Type} [Fintype W] [Fintype V] [Fintype U]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {n r u δ c t D a b : ℝ} {k : ℕ} {w : V → ℝ}

def accum (A : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => 2 * (accum A k + A k)

def grow (b : ℝ) (k : ℕ) := ((2:ℝ)^k)^2 * b

lemma list_estimate (μ : Weights W) (e : ∀ k, (Fin k → W) → ℝ)
    (A : ℕ → ℝ) (r : ℝ) (base : ∀ x, e 0 x = 0)
    (step : ∀ k x, μ.mean (fun v => e (k+1) (Observe.cons v x)) ≤
      2 * (e k x + A k / r)) (k : ℕ) :
    (draws k μ).mean (e k) ≤ accum A k / r := by
  induction k with
  | zero =>
    rw [show e 0 = fun _ => 0 from funext base,Weights.mean_const,accum,zero_div]
  | succ k ih =>
    rw [draws_cons_mean,accum,mul_div_assoc,add_div]
    apply ((draws k μ).mean_mono (step k)).trans
    rw [Weights.mean_scale,Weights.mean_add,Weights.mean_const]
    exact mul_le_mul_of_nonneg_left (add_le_add_left ih _) (by norm_num)

lemma twice_sq (x y : ℝ) : (x + y)^2 ≤ 2 * (x^2 + y^2) := by
  linarith only [sq_nonneg (x-y)]

lemma energy_add (μ : Weights W) (f g : W → ℝ) :
    energy μ (fun i => f i + g i) ≤ 2 * (energy μ f + energy μ g) := by
  apply (μ.mean_mono (fun i => twice_sq (f i) (g i))).trans_eq
  rw [Weights.mean_scale,Weights.mean_add]
  rfl

lemma tilt_abs (h : Input μ ν L n r u δ c) (ht : |t| ≤ c/4)
    (x : Fin k → W) (y : V) : |tilt L r t x y| ≤ 2^k := by
  obtain ⟨hl,hh⟩ := tilt_bounds h ht x y
  rwa [abs_of_nonneg ((by positivity : (0:ℝ) ≤ (1/2:ℝ)^k).trans hl)]

end Pivot
end Subthree.Weighted

