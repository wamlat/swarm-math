import Subthree.ProjectedMatrices

/-! Polarization on one side of a square recovers each mixed pair.
Insertions from the full coefficient algebra therefore stay in the space. -/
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

variable {A : Generator W (IJ I) n}

lemma polarize (ha : A ∈ family μ I n) (x y : ∀ i, W i → Vec (I i)) :
    against A (matrix μ x y) = against A ((1/2 : ℝ) •
      (matrix μ (fun i w => x i w + y i w) (fun i w => x i w + y i w) -
        matrix μ x x - matrix μ y y)) := by
  obtain ⟨z,_,he⟩ := ha
  rw [map_smul,map_sub,map_sub]
  funext i
  ext u v
  simp only [against,LinearMap.coe_mk, AddHom.coe_mk, he,matrix,feature_kernel,
    Pi.smul_apply,Pi.sub_apply, Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
    encode,Matrix.of_apply,inner_add_left]
  ring

lemma all_permitted (ha : A ∈ family μ I n) : mixed μ I n ≤ permitted μ A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,hx,hy,rfl⟩
  change against A (matrix μ x y) ∈ projected n (Generator.generated (family μ I n))
  rw [polarize ha]
  exact (permitted μ A).smul_mem _ ((permitted μ A).sub_mem
    ((permitted μ A).sub_mem (square_permitted ha (hx.add hy)) (square_permitted ha hx))
    (square_permitted ha hy))

theorem insertions [∀ i, DecidableEq (I i)] (ha : A ∈ family μ I n) :
    Support.Insertions A (algebra μ I n) (family μ I n)
      (Generator.generated (family μ I n)) := by
  intro B hb R hr
  apply (projected_val n _ (B.middle A R)).mp
  change act R.T B.T ∈ permitted μ A
  apply all_permitted ha
  apply hr.1
  obtain ⟨x,hx,he⟩ := hb
  rw [he]
  exact mixed_mem hx hx

end Quad
end Subthree.Frob
