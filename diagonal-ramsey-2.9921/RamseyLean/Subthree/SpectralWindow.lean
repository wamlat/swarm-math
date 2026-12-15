import Subthree.ParameterChoice

/-! Uniform small mass in the intermediate spectrum of the full quadratic row features. -/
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

def Window (u η c ρ n₀ t δ : ℝ) : Prop :=
  ∀ {W V : Type} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
    {μ : Weights W} {ν : Weights V} {T : W → V → ℝ} {n r : ℝ},
    Weighted.Input μ ν T n r u η c → n₀ ≤ n →
    ∀ D : Band μ (raw ν T r), (∀ l, D.value l ≤ δ) →
      (∀ l, D.g n l = 0 ∨ t^2 ≤ D.g n l) → D.mass < ρ

theorem spectral_window (u η c : ℝ) {ρ : ℝ} (hp : 0 < ρ) :
    ∃ n₀ t δ : ℝ, 1 ≤ n₀ ∧ 1 ≤ t ∧ 0 < δ ∧ Window u η c ρ n₀ t δ := by
  obtain ⟨B,hb⟩ := graph_budget u η c
  obtain ⟨s,hs,hs'⟩ := price_cut (M := massPrice u η c B) hp
  have hτ : 1 ≤ s^3 := one_le_pow₀ hs
  by_cases hh : 0 < testRate (s^3) u η c
  · obtain ⟨n₀,t,δ,ε,hn,ht,hl,hd,ha⟩ :=
      parameters_exist hτ hh hb.unit (Weighted.cost u η c*(2/c)^2)
    refine ⟨n₀,t,δ,hn,ht,hd,?_⟩
    intro W V _ _ _ _ μ ν T n r hi hk D hg hf
    have hu := ha.weaken (zero_le_one.trans hb.unit) hk le_rfl (zero_lt_one.trans_le ht) le_rfl
    have hm := graph_price hi hb (hn.trans hk) ht hl hs hu hd.le hg hf
    by_contra! hc
    exact hs'.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hc 3)
      (zero_le_one.trans hτ)).trans hm)
  refine ⟨1,1,1,le_rfl,le_rfl,zero_lt_one,?_⟩
  intro W V _ _ _ _ μ ν T n r hi
  exact (hh (test_rate_pos hi hτ)).elim

end Band

end Residual

end Subthree.Frob
