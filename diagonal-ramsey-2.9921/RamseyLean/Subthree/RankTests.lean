import Subthree.RetainedSplit

/-! Uniform control of projected energy is monotone in the fraction of spectrum retained. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

variable {γ q K₁ : ℝ}
variable {δ B M : ℝ}

variable {ρ ξ : ℝ}

def RankTest (μ : Weights W) (x : W → Vec I) (n B δ ρ : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] (A : Matrix J (I × I) ℝ), Op A 1 → ‖A‖^2 ≤ B*n^2 →
    ‖A * tailMatrix μ x δ‖^2 ≤ ρ

lemma tail_matrix_mono {δ' : ℝ} (hd : δ' ≤ δ) (A : Matrix J (I × I) ℝ) :
    ‖A * tailMatrix μ x δ'‖^2 ≤ ‖A * tailMatrix μ x δ‖^2 := by
  simp only [tailMatrix,Axes.retained_energy]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (Axes.retained_nn _ _ _)
  split
  · next hi => rw [ite_eq_left (hi.trans hd)]
  exact (zero_pow (by decide : (2:ℕ) ≠ 0)).le.trans (sq_nonneg _)

lemma RankTest.mono (h : RankTest μ x n B δ ρ) {B' δ' ρ' : ℝ} (hb : B' ≤ B)
    (hd : δ' ≤ δ) (hp : ρ ≤ ρ') : RankTest μ x n B' δ' ρ' := by
  intro J _ A ha hA
  exact (tail_matrix_mono hd A).trans
    ((h A ha (hA.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _)))).trans hp)

lemma rank_test (hn : 0 < n) (hb : B*a^2 ≤ ρ/3)
    (hf : (fixed μ x n a (t^2)).mass ≤ ρ/3) (hs : (slice μ x n t δ).mass < ρ/3) :
    RankTest μ x n B δ ρ := by
  intro J _ A ha hA
  exact (retained_split hn ha hA a t δ).trans (by linarith only [hb,hf,hs])

end Band

end Residual

end Subthree.Frob
