import Subthree.WeakProjection

/-! Quantitative weak approximation from trace norm estimates. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

def TraceApprox (n : ℕ → ℕ) (x : ℕ → Seq (Mats I J)) (y : Seq (Mats I J)) :=
  ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
    ∀ m, ∀ᶠ i in U, nuclear ((x m).val i - y.val i)/(n i:ℝ) ≤ a m

lemma pairing_bound (x y : Seq (Mats I J)) {c e : ℝ} (hc : 0 ≤ c)
    (hy : ∀ᶠ i in U, Op (y.val i) (c/(n i:ℝ)))
    (he : ∀ᶠ i in U, nuclear (x.val i)/(n i:ℝ) ≤ e) :
    |⟪image x,image y⟫| ≤ c*e := by
  apply le_of_tendsto (image_inner x y).abs
  filter_upwards [hy,he] with i hi hj
  apply (((nuclear_dual _).2 _ (div_nonneg hc (Nat.cast_nonneg _))) _ hi).trans
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hj hc

variable {x : ℕ → Seq (Mats I J)} {y : Seq (Mats I J)}

theorem TraceApprox.test (h : TraceApprox n x y) (z : Space (Mats I J)) (hz : z ∈ ops n I J) :
    Tendsto (fun m => ⟪image (x m),z⟫) atTop (𝓝 ⟪image y,z⟫) := by
  obtain ⟨a,ha,hb⟩ := h
  obtain ⟨c,hc,u,rfl,hu⟩ := hz
  rw [Metric.tendsto_nhds]
  intro ε he
  have ht := ha.const_mul c
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he)] with m hm
  rw [Real.dist_eq,← inner_sub_left]
  exact (pairing_bound (x m-y) u hc hu (hb m)).trans_lt hm

theorem TraceApprox.weak (h : TraceApprox n x y) {C : ℝ} (hx : ∀ m, ‖image (x m)‖ ≤ C)
    (w : Space (Mats I J)) :
    Tendsto (fun m => ⟪project n (image (x m)),w⟫) atTop (𝓝 ⟪project n (image y),w⟫) :=
  weak_to hx h.test w

end Subthree.Frob
