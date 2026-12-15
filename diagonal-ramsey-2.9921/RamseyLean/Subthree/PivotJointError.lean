import Subthree.PivotTangent

/-! The product error can be measured against the factors themselves. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Pivot
open Retain
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {x z : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
  {X Y : ∀ i, Matrix (I i) (J i) ℝ} {Z : ∀ i, Matrix (J i) (K i) ℝ}
  {B C M ε δ a b : ℝ}

open Observe
variable {k : ℕ} {f : Fin k → ∀ i, W i → V i → ℝ}
  {a₀ b₀ : Fin k → ∀ i, V i → Vec (W i)}

variable (hf : ∀ a, Expansion ν n (fun i => column (μ i) (f a i))
    (fun i => base (μ i)) (a₀ a))
lemma column_center {A D : Type} [Fintype A] (ρ : Weights A) (g : A → D → ℝ) :
    column ρ (fun w y => g w y - 1) = fun y => column ρ g y - base ρ := by
  funext y
  rw [column_sub,column_one]

lemma column_diff {A D : Type} [Fintype A] (ρ : Weights A) (g h : A → D → ℝ) :
    column ρ (fun w y => g w y - h w y) = fun y => column ρ g y - column ρ h y :=
  funext fun _ => column_sub ρ g h _

lemma encode_column {A D : Type} [Fintype A] [Fintype D] (ρ : Weights A) (σ : Weights D)
    (g : A → D → ℝ) : encode ρ σ g = (analysis σ (column ρ g))ᵀ := by
  rw [column_analysis,Matrix.transpose_transpose]

include hf

theorem joint_original :
    Columns ν n (fun i y =>
      column (draws k (μ i)) (product fun a => f a i) y - base (draws k (μ i)) -
      column (draws k (μ i)) (linearSum fun a w y => f a i w y - 1) y) := by
  let b₀ := fun a i y => column (μ i) (f a i) y - base (μ i)
  have he := tangent_error μ (a₀ := b₀) (b₀ := a₀)
    (fun a => (hf a).centered) (fun a => (hf a).moments) (fun a => (hf a).error)
  have hc := (joint hf).error.sub he
  simp only [b₀,sub_sub_sub_cancel_right] at hc
  simp only [sum_column,column_center]
  exact hc

theorem joint_test :
    Invisible n (fun i => encode (draws k (μ i)) (ν i)
      (fun w y => product (fun a => f a i) w y - 1 -
        linearSum (fun a w y => f a i w y - 1) w y)) := by
  have he := Invisible.transpose (joint_original hf)
  simp_rw [encode_column,column_diff,column_one]
  exact he

theorem joint_op (hn : Tendsto n U atTop) :
    SmallOp (fun i => encode (draws k (μ i)) (ν i)
      (fun w y => product (fun a => f a i) w y - 1)) := by
  have he := (joint hf).op hn
  have ht := he.transpose
  simp_rw [encode_column,column_center]
  exact ht


end Pivot

end Residual

end Subthree.Frob
