import Subthree.SampleLimit

/-! Maximizing a bilinear form on two real cubes only needs one bit from each side. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}

def corr (μ : Weights W) (ν : Weights V) (T : W → V → ℝ) (a : W → ℝ) (b : V → ℝ) :=
  μ.mean fun x => ν.mean fun y => a x * b y * T x y

def spin (b : Bool) : ℝ := if b then 1 else -1

lemma spin_abs (b : Bool) : |spin b| = 1 := by cases b <;> norm_num [spin]

lemma best_sign (μ : Weights W) {a : W → ℝ} (ha : ∀ x, |a x| ≤ M) (f : W → ℝ) :
    ∃ p : W → Bool, μ.mean (fun x => a x * f x) ≤
      M * μ.mean (fun x => spin (p x) * f x) := by
  refine ⟨fun x => decide (0 ≤ f x),?_⟩
  rw [← Weights.mean_scale]
  apply Weights.mean_mono
  intro x
  have he : spin (decide (0 ≤ f x)) = signOf (f x) := by simp [spin,signOf]
  rw [he,sign_abs]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (ha x) (abs_nonneg _)))

lemma corr_flip (μ : Weights W) (ν : Weights V) (T : W → V → ℝ) (a : W → ℝ) (b : V → ℝ) :
    corr μ ν T a b = corr ν μ (fun y x => T x y) b a := by
  rw [corr,Weights.mean_comm μ ν (fun x y => a x * b y * T x y)]
  simp only [corr,mul_comm (a _) (b _)]

lemma corr_max (μ : Weights W) (ν : Weights V) (T : W → V → ℝ)
    {a : W → ℝ} (ha : ∀ x, |a x| ≤ M) (b : V → ℝ) :
    ∃ p : W → Bool, corr μ ν T a b ≤ M * corr μ ν T (spin ∘ p) b := by
  simpa only [corr,mul_assoc,Weights.mean_scale,Function.comp_def] using
    best_sign μ ha (fun x => ν.mean fun y => b y * T x y)

end Subthree.Labels.Samples
