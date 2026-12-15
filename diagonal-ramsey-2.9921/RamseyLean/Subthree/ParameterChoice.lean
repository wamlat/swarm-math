import Subthree.ParameterSteps

/-! All cutoffs and the test step are fixed before specifying the finite graph. -/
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

theorem parameters_exist (hτ : 1 ≤ τ) (hg : 0 < γ) (hb : 1 ≤ B) (a : ℝ) :
    ∃ n t δ ε : ℝ, 1 ≤ n ∧ 1 ≤ t ∧ a ≤ t ∧ 0 < δ ∧ Parameters n t δ B τ ε γ := by
  obtain ⟨ε,he,he₁,he₂⟩ := choose_step hg
  obtain ⟨δ,hd,hd'⟩ := choose_endpoint (zero_lt_one.trans_le hτ) (zero_lt_one.trans_le hb)
  obtain ⟨t,ht,ha,hs,hk,hm,hr⟩ := choose_test_level τ he a
  let q := 1+(1+(1+(tailBudget+exp 1)))
  refine ⟨max 1 (q/ε),t,δ,ε,le_max_left _ _,ht,ha,hd,hτ,he,he₁,he₂,?_,hs,hk,?_,hr⟩
  · rw [mul_comm ε]
    exact (div_le_iff₀ he).mp (le_max_right _ _)
  rw [mul_add]
  exact (add_le_add hm hd').trans_eq (by norm_num)

omit [DecidableEq W] in
lemma test_rate_pos (hi : Weighted.Input μ ν T n r u η c) (hτ : 1 ≤ τ) :
    0 < testRate τ u η c := by
  have ht := zero_lt_one.trans_le hτ
  have hu := hi.tests.positive
  have hp : 0 < projRate u η c := (full_projections hi).positive
  unfold testRate
  positivity

end Band

end Residual

end Subthree.Frob
