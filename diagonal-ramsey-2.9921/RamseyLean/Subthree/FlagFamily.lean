import Subthree.FlatWidth

/-! Choose list constants independently of the dimension and the graph power. -/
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

namespace Flat
open Labels
variable {u₁ : J → Vec I} {m k : ℕ} {q ε δ d B : ℝ}

structure Constants (ε d b q : ℝ) (k : ℕ) (B : ℝ) : Prop where
  width : 0 < k
  bound : 0 < B
  count : d/ε^2/ε ≤ k
  size : d/ε^2 ≤ k
  rare : b/ε^2 ≤ B
  tails : exp 1/(q*ε^2) ≤ B

lemma constants (ε d b q : ℝ) : ∃ k B, Constants ε d b q k B := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (max (d/ε^2/ε) (d/ε^2)))
  obtain ⟨B,hB⟩ := exists_gt (max 0 (max (b/ε^2) (exp 1/(q*ε^2))))
  obtain ⟨hk₀,hk⟩ := max_lt_iff.mp hk
  obtain ⟨hb,hB⟩ := max_lt_iff.mp hB
  obtain ⟨hk₁,hk₂⟩ := max_lt_iff.mp hk
  obtain ⟨hb₁,hb₂⟩ := max_lt_iff.mp hB
  exact ⟨k,B,by exact_mod_cast hk₀,hb,hk₁.le,hk₂.le,hb₁.le,hb₂.le⟩

theorem flag_family [DecidableEq J] (he : 0 < ε) (hu : Axial u₁)
    (hx : Prior μ x m d b a C) (hp : Projected μ x m q)
    (hh : ∀ j, Large μ x m ε (u₁ j)) (hc : Constants ε d b q k B) :
    Labels.Family μ (flags x ε u₁) m k B := by
  have hn := hx.power
  refine ⟨by exact_mod_cast hn,hc.width,hc.bound,?_,fun i j => (hit_mem _ _ _ _).1,
    fun i j => (hit_mem _ _ _ _).2,?_,?_,flag_sums he hu hp hc.tails⟩
  · have hs := (width he hu hx hh).trans (mul_le_mul_of_nonneg_right hc.count (sq_nonneg _))
    exact_mod_cast hs
  · exact fun j => (rare he hx (hu.unit j)).trans (div_le_div_of_nonneg_right hc.rare hn.le)
  intro i
  push_cast
  exact (length_bound he hu hx i).trans (mul_le_mul_of_nonneg_right hc.size hn.le)

end Flat

end Residual

end Subthree.Frob
