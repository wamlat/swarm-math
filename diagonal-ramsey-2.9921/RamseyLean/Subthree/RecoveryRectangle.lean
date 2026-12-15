import Subthree.RecoveryCondition

/-! A masked linear cross moment is precisely a rectangle pairing. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Cells
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K W V : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {p q i : ℕ} {n : ℕ → ℕ} {C b ε δ : ℝ}
  {x : ∀ i, W i → Vec (K i)} {Z : Event W → Seq (Cols K)} {L : ℕ → Level W}
variable {T : Event W} {y : ∀ i, W i → Vec (I i)} {z : ∀ i, W i → Vec (J i)}
open Localize (productRows product_kernel)

lemma masked_rectangle (μ : ∀ i, Weights (W i)) (T : Event W) (i : ℕ)
    (x : W i → Vec (K i)) (y : W i → Vec (I i)) :
    ‖cross (μ i) x (fun w => mark T i w • y w)‖^2 =
      ∑ v ∈ (T i).toFinset, ∑ w ∈ (T i).toFinset,
        (μ i).mass v * (μ i).mass w * (⟪x v,x w⟫ * ⟪y v,y w⟫) := by
  rw [cross_avg,Weights.avg]
  have he : (T i).toFinset = univ.filter (fun w => w ∈ T i) := by ext; simp
  rw [he]
  simp only [sum_filter,real_inner_smul_left,real_inner_smul_right,mark,ite_mul,
    one_mul,zero_mul,mul_ite,mul_zero]
  apply sum_congr rfl
  intro v _
  by_cases hv : v ∈ T i <;> simp [hv]

end Subthree.Frob.Residual.Retain
