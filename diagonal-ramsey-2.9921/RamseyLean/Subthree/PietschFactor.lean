import Subthree.PietschNormalize

/-! Finite Pietsch factorization for an arbitrary reference law, including atoms of mass zero. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Pietsch
open _root_.Matrix
variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W]
  {ν : Weights V} {μ σ : Weights W} {L : W → V → ℝ}
  {K B C D R t : ℝ} {z : V → Vec I} {x u : Vec I} {Z : Matrix I I ℝ}

theorem Cube.factor (hc : Cube ν z B) (hb : 0 < B) :
    ∃ γ : Weights V, Ent.AC γ ν ∧ (∀ y, ν.mass y ≤ 2*γ.mass y) ∧
      ∀ f : V → ℝ, ‖Tensor.moment ν z f‖^2 ≤
        (2*(B*loss))^2 * γ.mean (fun y => f y ^ 2) := by
  obtain ⟨Z,hz,hm⟩ := widest ν z
  have hD := mul_pos hb loss_pos
  have hw : width ν z Z ≤ B*loss := hc.lift hb.le hz
  apply normalize (r := fun y => ‖Z*z y‖+B*loss) hD (fun _ =>
    le_add_of_nonneg_left (norm_nonneg _))
  · rw [Weights.mean_add,Weights.mean_const,two_mul]
    exact add_le_add_left hw _
  exact fun _ hu => (direction hz hm hD hu).trans
    (mul_le_mul_of_nonneg_left hw (by norm_num))

def columns (σ : Weights W) (L : W → V → ℝ) (y : V) : Vec W :=
  Residual.Pivot.scalar σ (fun i => L i y)

lemma column_mean (σ : Weights W) (ν : Weights V) (L : W → V → ℝ) (f : V → ℝ) :
    ‖Tensor.moment ν (columns σ L) f‖^2 = σ.mean (fun i => Ent.action ν L f i ^ 2) := by
  change _ = Weighted.energy σ (Ent.action ν L f)
  rw [← Residual.Pivot.scalar_sq]
  apply congrArg (fun x : Vec W => ‖x‖^2)
  ext i j
  simp only [Tensor.moment,meanVec,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,columns,
    Residual.Pivot.scalar,Tensor.vec,Matrix.of_apply,Ent.action,Weights.mean,mul_sum]
  exact sum_congr rfl fun y _ => by ring


end Pietsch

end Subthree
