import Subthree.FormFamily

/-! The left and right matrix sums are exactly the Gram matrices of the other two tensor splits. -/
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

omit [Fintype J] in
lemma family_left (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K) :
    sumGram (family μ n x y z) = form μ n y x z * (form μ n y x z)ᵀ := by
  ext j l
  rw [sumGram,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  have he (r : J) : family μ n x y z k r i = form μ n y x z r (i,k) := by
    have hh := congrFun (family_swap μ n x y z) k
    exact congrArg (fun A : Matrix I J ℝ => A i r) hh
  rw [Matrix.transpose_apply,Matrix.transpose_apply,he,he]

omit [Fintype I] in
lemma family_right (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K) :
    sumGram (fun k => (family μ n x y z k)ᵀ) =
      form μ n x y z * (form μ n x y z)ᵀ := by
  rw [family_swap,family_left]

lemma op_gram {A : Matrix I J ℝ} (h : Op A K₁) (hk : 0 ≤ K₁) :
    Op (A*Aᵀ) (K₁^2) := by
  rw [sq]
  exact Op.trans h hk (Op.transpose h hk)

end Localize

end Residual

end Subthree.Frob
