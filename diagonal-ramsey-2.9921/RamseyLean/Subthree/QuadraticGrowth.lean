import Subthree.QuadraticInput

/-! Pass the finite directional estimates to the abstract slot
hypotheses and apply the pairing theorem at every fixed order. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Quad
open Overlaps Tensor

variable {V W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {x y : ∀ i, W i → Vec (I i)}

def Family (μ : ∀ i, Weights (W i)) (n : ℕ → ℕ) (x : ∀ i, W i → Vec (I i)) :=
  ∃ (k : ℕ) (C : ℝ), ∀ᶠ i in U, SG (μ i) (x i) (n i) k C

lemma Family.moments (hx : Family μ n x) : HasMoments μ x := by
  obtain ⟨k,C,h⟩ := hx
  intro s
  refine ⟨(C^2*s)^s,?_⟩
  filter_upwards [h] with i hi
  rw [← power_square,abs_of_nonneg (sq_nonneg _),power_square]
  exact hi.kernel s

lemma Family.growth (hx : Family μ n x) : Growth μ x 1 := by
  have hb := hx.moments
  obtain ⟨k,C,h⟩ := hx
  refine ⟨C^2,sq_nonneg _,Eventually.of_forall fun s => ?_⟩
  rw [Real.rpow_one]
  exact le_of_tendsto (hb s).converges (h.mono fun _ hi => hi.kernel s)

lemma Family.diffuse (hx : Family μ n x) (hn : Tendsto n U atTop) :
    Diffuse μ x := by
  intro z
  have h := hx.moments
  obtain ⟨k,C,hk⟩ := hx
  have hs := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)).const_div_atTop C
  have hh := le_of_tendsto_of_tendsto (h.second_limit z) (hs.mul ((image_norm z).pow 2))
    (hk.mono fun i hi => hi.covariance (z.val i))
  rw [zero_mul] at hh
  exact le_antisymm hh (h.second_nonneg z)

theorem Family.pairings (hx : Family μ n x) (hn : Tendsto n U atTop)
    (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] :
    Captured hx.moments A :=
  subgaussian_pairings hx.moments (hx.diffuse hn) hx.growth

end Quad
end Subthree.Frob
