import Subthree.PivotColumns

/-! Weighted product laws on tuples split into a first row and the remaining independent rows. -/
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

def consEquiv (W : Type) (k : ℕ) : W × (Fin k → W) ≃ (Fin (k+1) → W) :=
  Fin.consEquiv (fun _ => W)

def product (f : Fin k → W → V → ℝ) (w : Fin k → W) (y : V) :=
  ∏ a, f a (w a) y

def linearSum (x : Fin k → W → V → ℝ) (w : Fin k → W) (y : V) :=
  ∑ a, x a (w a) y

lemma base_cons (μ : Weights W) (k : ℕ) :
    base (draws (k+1) μ) = Tensor.box (consEquiv W k) (base μ) (base (draws k μ)) := by
  ext a _
  obtain ⟨⟨w,b⟩,rfl⟩ := (consEquiv W k).surjective a
  simp only [base,Tensor.box,Tensor.vec,Matrix.of_apply,Equiv.symm_apply_apply]
  change √((draws _ μ).mass (Observe.cons w b)) = _
  rw [draws_cons,mul_comm,Real.sqrt_mul (μ.nonneg _)]

omit [Fintype V] in
lemma product_cons (μ : Weights W) (f : Fin (k+1) → W → V → ℝ) :
    column (draws (k+1) μ) (product f) =
      paired (consEquiv W k) (column μ (f 0))
        (column (draws k μ) (product fun a => f a.succ)) := by
  funext y
  ext a _
  obtain ⟨⟨w,b⟩,rfl⟩ := (consEquiv W k).surjective a
  simp only [column,paired,Tensor.box,Tensor.vec,Matrix.of_apply,Equiv.symm_apply_apply]
  change √((draws _ μ).mass (Observe.cons w b)) * product f (Observe.cons w b) y = _
  rw [draws_cons,Real.sqrt_mul (Weights.nonneg _ _)]
  unfold product
  rw [Fin.prod_univ_succ]
  simp only [Observe.cons,Fin.cons_zero,Fin.cons_succ]
  ring


end Pivot

end Residual

end Subthree.Frob
