import Subthree.SliceTransfer

/-! For each prescribed tolerance the same interval gives a small mass for every dominated kernel. -/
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

variable [DecidableEq J] {δ' ρ n₀ : ℝ}

def Uniform (u η c ρ n₀ t δ : ℝ) : Prop :=
  ∀ {W V J : Type} [Fintype W] [Fintype V] [Fintype J] [DecidableEq W] [DecidableEq J]
    {μ : Weights W} {ν : Weights V} {T : W → V → ℝ} {n r : ℝ},
    Weighted.Input μ ν T n r u η c → n₀ ≤ n → ∀ y : W → Vec J,
      (Matrix.of (Weighted.gram ν T r) - Matrix.of (kernel y)).PosSemidef →
        (slice μ y n t δ).mass < ρ

lemma adjust_endpoint (hp : 0 < ρ) (hd : 0 < δ) (M : ℝ) :
    ∃ δ' : ℝ, 0 < δ' ∧ 4*δ⁻¹*(δ'*M) ≤ ρ/2 := by
  let δ' := ρ/2/(4*δ⁻¹*(|M|+1))
  have he : 0 < δ' := by unfold δ'; positivity
  refine ⟨δ',he,?_⟩
  have hu : M ≤ |M|+1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu he.le)
    (show 0 ≤ 4*δ⁻¹ by positivity)).trans
  rw [mul_left_comm]
  exact (div_mul_cancel₀ _ (by positivity : 4*δ⁻¹*(|M|+1) ≠ 0)).le

theorem uniform_slice (u η c : ℝ) (hp : 0 < ρ) :
    ∃ n₀ t δ : ℝ, 1 ≤ n₀ ∧ 1 ≤ t ∧ 0 < δ ∧ Uniform u η c ρ n₀ t δ := by
  obtain ⟨n₀,t,δ,hn,ht,hd,hu⟩ := spectral_window u η c (show 0 < ρ/4 by positivity)
  obtain ⟨δ',he,he'⟩ := adjust_endpoint hp hd (Weighted.momentBound
    (tailRate u η c) (2*Weighted.rowBudget u η) 4)
  refine ⟨n₀,2*t,δ',hn,by linarith only [ht],he,?_⟩
  intro W V J _ _ _ _ _ μ ν T n r hi hk y hy
  classical
  rw [← raw_gram ν T (hi.power.trans_le hi.low).le] at hy
  obtain ⟨ha,hb⟩ := slice_bounds (μ := μ) (x := raw ν T r) (n := n) (t := t) hd.le
  have hh := hu hi hk _ ha hb
  apply (slice_transfer hi.power hd he.le hy μ t).trans_lt
  have hc := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (higher_prior (raw_prior hi) 4) he.le)
    (show 0 ≤ 4*δ⁻¹ by positivity)).trans he'
  linarith only [hc,hh]

end Band

end Residual

end Subthree.Frob
