import Subthree.QuadraticAlgebra

/-! The raw row matrices whose bounded classes project into a given
closed space form a linear subspace before taking the quotient. -/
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

def values (W : ℕ → Type) [∀ i, Fintype (W i)] :
    Seq (Mats W W) →ₗ[ℝ] (∀ i, Mats W W i) where
  toFun z := z.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def projected (n : ℕ → ℕ) (M : Submodule ℝ (Space (Mats W W))) :
    Submodule ℝ (∀ i, Mats W W i) :=
  (M.comap ((project n).toLinearMap.comp (Ultra.quotient _))).map (values W)

lemma projected_val (n : ℕ → ℕ) (M : Submodule ℝ (Space (Mats W W)))
    (z : Seq (Mats W W)) :
    z.val ∈ projected n M ↔ project n (image z) ∈ M := by
  constructor
  · rintro ⟨x,hx,he⟩
    have hxz : x = z := Ultra.Seq.ext (congrFun he)
    subst x
    exact hx
  exact fun h => ⟨z,h,rfl⟩

def against (A : Generator W (IJ I) n) : Raw W I →ₗ[ℝ] (∀ i, Mats W W i) where
  toFun Z i := Z i * (A.T i)ᵀ
  map_add' _ _ := funext fun _ => Matrix.add_mul _ _ _
  map_smul' c Z := funext fun i => Matrix.smul_mul c (Z i) (A.T i)ᵀ

def permitted (μ : ∀ i, Weights (W i)) (A : Generator W (IJ I) n) : Submodule ℝ (Raw W I) :=
  (projected n (Generator.generated (family μ I n))).comap (against A)

lemma square_permitted {A : Generator W (IJ I) n} (ha : A ∈ family μ I n)
    (hx : Family μ n x) : matrix μ x x ∈ permitted μ A := by
  obtain ⟨B,hb,he⟩ := hx.realize
  rw [← he]
  exact (projected_val n _ (B.pair A)).mpr (Generator.pair_mem hb ha)

end Quad
end Subthree.Frob
