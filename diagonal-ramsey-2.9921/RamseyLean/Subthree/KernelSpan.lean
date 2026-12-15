import Subthree.QuadraticTerms

/-! Lift the approximating linear combinations from the quotient back to functions of the two vertices. -/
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

lemma finite_terms {v : Space (Mats W W)} (hv : v ∈ Submodule.span ℝ (terms μ I n)) :
    ∃ K ∈ Submodule.span ℝ (tests μ I n), represents μ K v := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨K,hK,h⟩ := h
    exact ⟨K,Submodule.subset_span hK,h⟩
  | zero =>
    refine ⟨0,Submodule.zero_mem _,0,map_zero (Ultra.quotient _),?_⟩
    filter_upwards with i
    change (0 : Mats W W i) = _
    ext w v
    simp [encode]
  | add u v _ _ hu hv =>
    obtain ⟨K,hK,a,rfl,ha⟩ := hu
    obtain ⟨L,hL,b,rfl,hb⟩ := hv
    refine ⟨K+L,Submodule.add_mem _ hK hL,a+b,map_add (Ultra.quotient _) _ _,?_⟩
    filter_upwards [ha,hb] with i hi gi
    change a.val i + b.val i = _
    rw [hi,gi]
    ext w v
    simp [encode,mul_add]
  | smul c v _ hv =>
    obtain ⟨K,hK,a,rfl,ha⟩ := hv
    refine ⟨c • K,Submodule.smul_mem _ c hK,c • a,Ultra.image_smul c a,?_⟩
    filter_upwards [ha] with i hi
    change c • a.val i = _
    rw [hi]
    ext w v
    simp only [encode,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,Pi.smul_apply]
    ring

theorem approximation [∀ i, DecidableEq (I i)] (hn : Tendsto n U atTop)
    {z : Seq (Mats W W)} (hz : image z ∈ Generator.generated (family μ I n))
    {ε : ℝ} (he : 0 < ε) :
    ∃ K ∈ Submodule.span ℝ (tests μ I n),
      ∀ᶠ i in U, ‖z.val i - encode (μ i) (μ i) (K i)‖^2 < ε := by
  obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp (terms_dense hn hz) _ (Real.sqrt_pos.mpr he)
  obtain ⟨K,hK,a,rfl,ha⟩ := finite_terms hv
  refine ⟨K,hK,?_⟩
  filter_upwards [ha,(image_dist z a).eventually (gt_mem_nhds hd)] with i hi gi
  rw [← hi,← dist_eq_norm]
  exact (pow_lt_pow_left₀ gi dist_nonneg (by decide : 2 ≠ 0)).trans_eq (Real.sq_sqrt he.le)

end Quad
end Subthree.Frob
