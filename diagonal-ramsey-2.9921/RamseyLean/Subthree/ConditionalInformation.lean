import Subthree.RootPosterior

/-! The average conditional relative entropy equals the coupling's mutual information. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

open Ent Observe
variable {x y : W → Vec I} {f : W → ℝ} {n m : ℕ}

lemma factor_log (h : Balanced μ R) (i j : W) (hi : 0 < R i j^2) :
    log ((posterior h i).mass j)-log (μ.mass j) =
      log (R i j^2)-log (μ.mass i*μ.mass j) := by
  have h₁ : 0 < μ.mass i := hi.trans_le ((single_le_sum (f := fun j => R i j^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans_eq (h.row i))
  have h₂ : 0 < μ.mass j := hi.trans_le ((single_le_sum (f := fun i => R i j^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq (h.col j))
  rw [posterior_mass h h₁,Real.log_div hi.ne' h₁.ne',Real.log_mul h₁.ne' h₂.ne']
  ring

lemma posterior_kl (h : Balanced μ R) :
    μ.mean (fun i => KL (posterior h i) μ) = information μ R := by
  unfold KL
  rw [posterior_joint h (fun i j => log ((posterior h i).mass j) - log (μ.mass j))]
  apply eq_mean (coupling h)
  exact fun ⟨i,j⟩ hij => factor_log h i j hij

lemma info_nonneg (h : Balanced μ R) : 0 ≤ information μ R := by
  rw [← posterior_kl h]
  exact μ.mean_nonneg fun i => Ent.nonneg (posterior_ac h i)


end Coupling

end Subthree.Frob
