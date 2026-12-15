import Subthree.PairClosure

/-! Separate a vector into its pairing component and its orthogonal
remainder. This gives a two-case test for continuous linear maps. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

open Overlaps
variable {W : ℕ → Type} [∀ i, Fintype (W i)]
  (μ : ∀ i, Weights (W i)) (T : ∀ i, W i → Vec (I i))

variable {μ T} (h : HasMoments μ T)

def remainder (v : Space (Slots A I)) := v - (pairs h A).starProjection v

lemma remainder_perp (v : Space (Slots A I)) : remainder h v ∈ (pairs h A)ᗮ :=
  Submodule.sub_starProjection_mem_orthogonal _

lemma pairing_cases (F : Space (Slots B I) →L[ℝ] Space (Slots A I)) (v : Space (Slots A I))
    (hp : ∀ x : Seq (Slots B I), image x ∈ pairs h B → ⟪v,F (image x)⟫ = 0)
    (hn : ∀ x : Seq (Slots B I), image x ∈ (pairs h B)ᗮ → ⟪v,F (image x)⟫ = 0)
    (x : Space (Slots B I)) : ⟪v,F x⟫ = 0 := by
  obtain ⟨y,hy⟩ := representative ((pairs h B).starProjection x)
  obtain ⟨z,hz⟩ := representative (remainder h x)
  have hu := hp y (hy.symm ▸ (pairs h B).starProjection_apply_mem x)
  have hv := hn z (hz.symm ▸ remainder_perp h x)
  rw [hy] at hu
  rw [hz,remainder,map_sub,inner_sub_right,hu,sub_zero] at hv
  exact hv

lemma Captured.null {h : HasMoments μ T} (ha : Captured h A)
    {x : Seq (Slots A I)} (hx : image x ∈ (pairs h A)ᗮ) :
    second μ (rowPower A T) x = 0 :=
  ((h.rows A).zero_iff x).mpr fun f =>
    (Submodule.mem_orthogonal' _ _).mp hx _ (ha f)

end Tensor
end Subthree.Frob
