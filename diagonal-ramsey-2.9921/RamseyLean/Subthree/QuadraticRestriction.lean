import Subthree.QuadraticPacking

/-! Restriction to any subset of rows commutes with taking the
quadratic feature. Hence the generated kernel space is rectangle stable. -/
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

variable [∀ i, DecidableEq (W i)]

theorem restricts : Generator.Restricts (family μ I n) := by
  intro s A ha
  obtain ⟨x,hx,he⟩ := ha
  let g (i : ℕ) (w : W i) := if w ∈ s i then (1:ℝ) else 0
  have hg (i : ℕ) (w : W i) : |g i w| ≤ 1 := by unfold g; split <;> norm_num
  obtain ⟨B,hb,hB⟩ := (hx.mask g hg).realize
  refine ⟨B,hb,fun i => ?_⟩
  rw [hB,he]
  ext w j
  by_cases hw : w ∈ s i <;>
    simp [matrix,indicator,Matrix.diagonal_mul,feature_entry,g,hw]

omit [∀ i, DecidableEq (W i)] in
lemma feature_pair {A B : Generator W (IJ I) n}
    (ha : A ∈ family μ I n) (hb : B ∈ family μ I n) :
    ∃ x y : ∀ i, W i → Vec (I i), Family μ n x ∧ Family μ n y ∧
      ∀ i, (A.pair B).val i = encode (μ i) (μ i) (fun u v => ⟪x i u,y i v⟫^2) := by
  obtain ⟨x,hx,he⟩ := ha
  obtain ⟨y,hy,hf⟩ := hb
  refine ⟨x,y,hx,hy,fun i => ?_⟩
  change A.T i * (B.T i)ᵀ = _
  rw [he,hf,matrix,matrix,feature_kernel]
  simp only [pow_two]

end Quad
end Subthree.Frob
