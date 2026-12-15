import Subthree.EntropySegment

/-! A family of rational inequalities implies a relative entropy comparison. -/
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

structure Compatible (p q : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  support : ∀ i, 0 < p i → 0 < q i

def path (p q : I → ℝ) (t : ℝ) := ∑ i, term (p i) (q i) t
def rate (p q : I → ℝ) (t : ℝ) := ∑ i, slope (p i) (q i) t
def test (p q : I → ℝ) (t : ℝ) := ∑ i, fraction (p i) (q i) t
def cost (p q : I → ℝ) := ∑ i, p i*(log (p i)-log (q i))

lemma Compatible.deriv (hp : Compatible p q) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (path p q) (rate p q t) t :=
  HasDerivAt.fun_sum (u := Finset.univ) (A := fun i => term (p i) (q i))
    (fun i _ => term_deriv (hp.nonneg i) (hp.support i) ht)

lemma Compatible.mul_rate (hp : Compatible p q) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t*rate p q t = (∑ i, p i)-test p q t := by
  unfold rate test
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => slope_eq (hp.nonneg i) (hp.support i) ht

lemma path_zero (p q : I → ℝ) : path p q 0 = 0 := by simp [path,term]

lemma path_one (p q : I → ℝ) : path p q 1 = -cost p q := by
  simp only [path,term,sub_self,zero_mul,one_mul,zero_add,cost,← sum_neg_distrib,
    ← mul_neg,neg_sub]

lemma compare_cost (hp : Compatible p q) (hf : Compatible f g)
    (he : ∑ i, p i = ∑ j, f j)
    (hh : ∀ t ∈ Set.Ioo (0:ℝ) 1, test p q t ≤ test f g t) :
    cost p q ≤ cost f g := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (fun s => path p q s-path f g s) (rate p q t-rate f g t) t :=
    (hp.deriv ht).sub (hf.deriv ht)
  have hm : MonotoneOn (fun s => path p q s-path f g s) (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => rate p q t-rate f g t)
      (convex_Icc _ _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt
    intro t ht
    have h := interior_subset ht
    rw [interior_Icc] at ht
    apply nonneg_of_mul_nonneg_right _ ht.1
    rw [mul_sub,hp.mul_rate h,hf.mul_rate h,he]
    exact sub_nonneg.mpr (sub_le_sub_left (hh t ht) _)
  have h := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [path_zero,path_one] at h
  linarith


end Coupling

end Subthree.Frob
