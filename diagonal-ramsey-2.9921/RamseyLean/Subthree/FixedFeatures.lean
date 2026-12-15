import Subthree.RankLimit

/-! At the reciprocal scale the projected quadratic features have bounded directional variance and mean energy. -/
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

lemma fixed_values (hn : 0 < n) (hb : 0 < b) (μ : Weights W) (x : W → Vec I) (a : ℝ) :
    let D := fixed μ x n a b
    (∀ l, D.value l = 0 ∨ a ≤ n*D.value l) ∧ (∀ l, D.value l ≤ b/n) := by
  classical
  let D := fixed μ x n a b
  have hh (l : I × I) : D.value l = 0 ∨ a ≤ n*D.value l ∧ n*D.value l ≤ b := by
    unfold D fixed ofSet value pick
    simp only [Set.mem_ofPred_eq]
    split
    · next h => exact Or.inr (by simpa only [one_mul] using h)
    simp
  refine ⟨fun l => (hh l).imp_right And.left,?_⟩
  intro l
  rcases hh l with h|⟨_,h⟩
  · rw [h]
    positivity
  exact (le_div_iff₀' hn).mpr h

lemma fixed_prior (h : Prior μ x n d b a C) {l r : ℝ} (hl : 0 < l) (hr : l < r) :
    let D := fixed μ x n l r
    Variance μ D.z (r/n) ∧
      μ.mean (fun i => ‖D.z i‖^2) ≤ (Weighted.momentBound a C 4/l)*n ∧
      ∀ p : ℕ, gramMoment μ D.z p ≤ Weighted.momentBound a C (2*p) := by
  let D := fixed μ x n l r
  have hn := h.power
  have hp := hl.trans hr
  obtain ⟨h₁,h₂⟩ := fixed_values hn hp μ x l
  refine ⟨D.z_variance (by positivity) h₂,?_,fun p => (D.moments p).trans (higher_prior h _)⟩
  rw [div_mul_eq_mul_div,le_div_iff₀' hl,mul_comm _ n]
  exact (D.z_energy h₁).trans (mul_le_mul_of_nonneg_left
    (D.mass_le.trans (higher_prior h 4)) hn.le)

end Band

end Residual

end Subthree.Frob
