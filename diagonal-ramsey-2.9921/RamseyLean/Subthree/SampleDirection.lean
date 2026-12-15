import Subthree.SampleFit

/-! Near minimal squared error bounds every admissible improvement. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}
open Frob.Residual.Retain.Chaos (clipped clipped_mem clip_distance)
variable {K P H : W → V → ℝ} {a ε : ℝ}

omit [Fintype W] [Fintype V] in
lemma residual_range (hK : ∀ x y, K x y ∈ Set.Icc (0:ℝ) M)
    (hP : ∀ x y, P x y ∈ Set.Icc (0:ℝ) M) (x : W) (y : V) :
    |(K-P) x y| ≤ M := by
  rw [Pi.sub_apply,Pi.sub_apply,abs_le]
  have ⟨hk,hk'⟩ := hK x y
  have ⟨hp,hp'⟩ := hP x y
  constructor <;> linarith

lemma risk_nn (μ : Weights W) (ν : Weights V) (K P : W → V → ℝ) :
    0 ≤ risk μ ν K P := μ.mean_nonneg fun _ => ν.mean_nonneg fun _ => sq_nonneg _

lemma risk_le (μ : Weights W) (ν : Weights V) (hK : ∀ x y, K x y ∈ Set.Icc (0:ℝ) M)
    (hP : ∀ x y, P x y ∈ Set.Icc (0:ℝ) M) :
    risk μ ν K P ≤ M^2 :=
  μ.mean_le fun x => ν.mean_le fun y =>
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (residual_range hK hP x y) _)

lemma direction_bound (hK : ∀ x y, K x y ∈ Set.Icc (0:ℝ) M)
    (hH : ∀ x y, |H x y| ≤ B) (ha : 0 < a) {b : ℝ}
    (hp : risk μ ν K P ≤ b+a^2) (hl : b-a^2 ≤ risk μ ν K (move M a P H)) :
    bracket μ ν (K-P) H ≤ a * (2+B^2) := by
  have he := hl.trans (improve μ ν hK P hH a)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*a)
  nlinarith only [hp,he,sq_nonneg a,mul_nonneg (sq_nonneg a) (sq_nonneg B)]

end Subthree.Labels.Samples
