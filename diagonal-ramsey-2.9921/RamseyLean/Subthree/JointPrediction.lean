import Subthree.MeanCoordinates

/-! Use both coordinate embeddings of the direct sum to obtain subgaussian errors for a single partition. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

variable {m : ℕ} {L₁ : Fin m → Matrix I I ℝ} {L₂ : Fin m → Matrix J J ℝ}

variable {v v' : Fin m → W → Vec I} {e e' : Fin m → W → Vec J}

variable {y' : W → Vec J}

variable {H : ℝ} {N : Matrix W W ℝ} {Z : Matrix W I ℝ}

open Quad.Partition Observe
variable [DecidableEq W] {t : W → W} {l : ℕ}

def Directional (μ : Weights W) (x : W → Vec I) (a : ℝ) :=
  ∀ (v : Vec I) (p : ℕ), μ.mean (fun i => ⟪x i,v⟫^(2*p)) ≤
    (Quad.Partition.factor*p*‖v‖^2/a)^p

lemma simultaneous_prediction (μ : Weights W) (hx : ∀ i, ‖x i‖ ≤ B)
    (hy : ∀ i, ‖y i‖ ≤ B) (hb : 0 < B) (ha : 0 < a) :
    ∃ t, info μ t ≤ a*(2*B)^2 ∧ Directional μ (noise μ t x) a ∧
      Directional μ (noise μ t y) a := by
  obtain ⟨t,h⟩ := best μ (stacked x y) a
  have hs (i : W) : ‖stacked x y i‖ ≤ 2*B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [stacked,pair_norm]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (hx i) 2,
      pow_le_pow_left₀ (norm_nonneg _) (hy i) 2,sq_nonneg B]
  refine ⟨t,h.budget ha.le hs,?_,?_⟩
  · intro v p
    simpa only [noise_inner,stacked,pair_inner,pair_norm,inner_zero_right,norm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using h.moments ha (pairVec v 0) p
  · intro v p
    simpa only [noise_inner,stacked,pair_inner,pair_norm,inner_zero_right,norm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] using h.moments ha (pairVec 0 v) p

end Localize

end Residual

end Subthree.Frob
