import Subthree.PivotDraws

/-! Sums of single-pivot terms are exactly the linear part of an independent product. -/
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

namespace Pivot
open Retain
variable {H G : Type} [Fintype H] [Fintype G]
  {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix K W ℝ} {e : I × J ≃ L}

open Observe
variable {m k : ℕ}

def tangent (μ : Weights W) : (k : ℕ) → (Fin k → V → Vec W) → V → Vec (Fin k → W)
  | 0, _ => fun _ => 0
  | k+1, z => linearPair (consEquiv W k) (base μ) (base (draws k μ)) (z 0)
      (tangent μ k (fun a => z a.succ))

omit [Fintype V] in
lemma sum_cons (μ : Weights W) (f : Fin (k+1) → W → V → ℝ) :
    column (draws (k+1) μ) (linearSum f) =
      linearPair (consEquiv W k) (base μ) (base (draws k μ)) (column μ (f 0))
        (column (draws k μ) (linearSum fun a => f a.succ)) := by
  funext y
  ext a _
  obtain ⟨⟨w,b⟩,rfl⟩ := (consEquiv W k).surjective a
  simp only [column,linearPair,base,Tensor.box,Tensor.vec,Matrix.of_apply,Equiv.symm_apply_apply,
    Matrix.add_apply]
  change √((draws _ μ).mass (Observe.cons w b)) * linearSum f (Observe.cons w b) y = _
  rw [draws_cons,Real.sqrt_mul (Weights.nonneg _ _)]
  unfold linearSum
  rw [Fin.sum_univ_succ]
  simp only [Observe.cons,Fin.cons_zero,Fin.cons_succ]
  ring

omit [Fintype V] in
lemma sum_column (μ : Weights W) (f : Fin k → W → V → ℝ) :
    column (draws k μ) (linearSum f) = tangent μ k (fun a => column μ (f a)) := by
  induction k with
  | zero =>
    funext y
    ext
    simp [linearSum,column,Tensor.vec,tangent]
  | succ k ih =>
    rw [sum_cons,ih,tangent]

omit [Fintype V] in
lemma product_zero (μ : Weights W) (f : Fin 0 → W → V → ℝ) :
    column (draws 0 μ) (product f) = fun _ => base (draws 0 μ) := by
  funext y
  ext
  simp [product,column,Tensor.vec,base]


end Pivot

end Residual

end Subthree.Frob
