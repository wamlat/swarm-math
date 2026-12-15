import Subthree.RankTests

/-! Compactness follows from vanishing mass in every fixed interval on the scale of the reciprocal power. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Band
variable {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (I i)]
  [∀ i, DecidableEq (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}

def Compact (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i)) (n : ℕ → ℕ) : Prop :=
  ∀ B : ℝ, 0 < B → ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ i in U, RankTest (μ i) (x i) (n i) B δ ρ

def Vanishing (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i)) (n : ℕ → ℕ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∀ ξ : ℝ, 0 < ξ →
    ∀ᶠ i in U, (fixed (μ i) (x i) (n i) a b).mass ≤ ξ

def Intermediate (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i)) (n : ℕ → ℕ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ t δ : ℝ, 1 ≤ t ∧ 0 < δ ∧
    ∀ᶠ i in U, (slice (μ i) (x i) (n i) t δ).mass < ρ

lemma low_threshold {B ρ : ℝ} (hb : 0 < B) (hp : 0 < ρ) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ B*a^2 ≤ ρ/3 := by
  let a := min (1/2) (√(ρ/3/B))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,(min_le_left _ _).trans_lt (by norm_num),?_⟩
  rw [← le_div_iff₀' hb]
  exact (pow_le_pow_left₀ ha.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))

theorem compact_of_fixed (hn : ∀ᶠ i in U, 0 < n i)
    (hi : Intermediate μ x n) (hf : Vanishing μ x n) : Compact μ x n := by
  intro B hb ρ hp
  obtain ⟨a,ha,ha',hh⟩ := low_threshold hb hp
  have he : 0 < ρ/3 := by positivity
  obtain ⟨t,δ,ht,hd,hs⟩ := hi _ he
  refine ⟨δ,hd,?_⟩
  filter_upwards [hn,hs,hf a (t^2) ha (ha'.trans_le (one_le_pow₀ ht)) _ he] with i hk hu hl
  exact rank_test (by exact_mod_cast hk) hh hl hu

end Band

end Residual

end Subthree.Frob
