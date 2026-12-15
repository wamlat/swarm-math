import Subthree.ResponseMajorant

/-! Uniform list parameters after truncation. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Signs
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {R : W → V → ℝ} {X : Matrix W I ℝ}
  {s a b c d u η : ℝ}
variable {f : W → I → ℝ} {n k : ℕ} {C : ℝ}
variable {B : ℝ} {g : V → I → ℝ}

def responseWidth (k : ℕ) (a c d : ℝ) := k + ⌈c*(a*d)^2⌉₊
def responseConstant (B a c d : ℝ) := c*(B*a^2) + exp 1 / (exponent d/a^2/c)

theorem response_family (h : Bounds ν μ (Weighted.flip R) n b d)
    (hl : Weighted.Op ν μ (Weighted.flip R) B) (hb : 0 ≤ B) (hn : 0 < n)
    (hk : 0 < k) (hi : Fintype.card I ≤ k*n^2)
    (ha : 0 < a) (hop : Op X (a/√(n:ℝ))) (hc : 0 < c)
    (h0 : ∀ y l, 0 ≤ g y l) (h1 : ∀ y l, g y l ≤ 1)
    (hg : ∀ y l, g y l ≤ c * response μ R X y l ^ 2) :
    Family ν g n (responseWidth k a c d) (responseConstant B a c d) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he := exponent_pos h.pos
  have hw : k ≤ responseWidth k a c d := Nat.le_add_right _ _
  refine ⟨hn,hk.trans_le hw,by unfold responseConstant; positivity,
    hi.trans (Nat.mul_le_mul_right _ hw),h0,h1,?_,?_,?_⟩
  · intro l
    apply (mean_majorant hl hb hop hp hc.le hg l).trans
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp.le
  · intro y
    apply (length_majorant (fun i y => h.size y i) hop ha.le hp hc.le hg y).trans
    have hh : c*(a*d)^2 ≤ (responseWidth k a c d:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_left _ k)
    push_cast
    exact mul_le_mul_of_nonneg_right hh hp.le
  intro S hs p hp'
  have hx := exp_majorant h hp ha hop hc hg S (by exact_mod_cast hs)
  apply (exp_linear (fun y => ps_nn h0 S y) (by positivity) hx hp').trans
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_add_of_nonneg_left (by positivity)

end Subthree.Frob
