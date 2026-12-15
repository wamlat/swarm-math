import Subthree.CommonObservation

/-! Equality with an error decaying faster than every inverse log
power. An explicit envelope is retained, even along the ultrafilter. -/
noncomputable section
namespace Subthree.Ultra
open Real Filter Finset
open scoped Topology RealInnerProductSpace

variable {H : ℕ → Type} [∀ n, SeminormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℝ (H n)]

variable {n : ℕ → ℕ} {x y z : ∀ i, H i}

def Rapid (n : ℕ → ℕ) (x y : ∀ i, H i) :=
  ∃ b : ℕ → ℝ, Rates.Rapid b ∧ ∀ᶠ i in U, dist (x i) (y i) ≤ b (n i)

namespace Rapid

omit [∀ n, InnerProductSpace ℝ (H n)] in
lemma of_sq {b : ℕ → ℝ} (hb : Rates.Rapid b)
    (h : ∀ᶠ i in U, ‖x i - y i‖^2 ≤ b (n i)) : Rapid n x y := by
  refine ⟨_,hb.sqrt,?_⟩
  filter_upwards [h] with i hi
  rw [dist_eq_norm]
  exact Real.le_sqrt_of_sq_le hi

omit [∀ n, InnerProductSpace ℝ (H n)] in
lemma symm (h : Rapid n x y) : Rapid n y x := by
  obtain ⟨b,hb,h⟩ := h
  exact ⟨b,hb,h.mono fun _ hi => (dist_comm _ _).trans_le hi⟩

omit [∀ n, InnerProductSpace ℝ (H n)] in
lemma trans (h : Rapid n x y) (g : Rapid n y z) : Rapid n x z := by
  obtain ⟨a,ha,hu⟩ := h
  obtain ⟨b,hb,hv⟩ := g
  refine ⟨_,ha.add hb,?_⟩
  filter_upwards [hu,hv] with i hi hj using
    (dist_triangle _ (y i) _).trans (add_le_add hi hj)

omit [∀ n, InnerProductSpace ℝ (H n)] in
lemma limit (h : Rapid n x y) (hn : Tendsto n U atTop) (d : ℕ) :
    Tendsto (fun i => (Rates.ell (n i))^d * dist (x i) (y i)) U (𝓝 0) := by
  obtain ⟨b,hb,h⟩ := h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((hb d).comp hn)
  · exact Eventually.of_forall fun i =>
      mul_nonneg (pow_nonneg (Rates.ell_pos _).le _) dist_nonneg
  exact h.mono fun _ hi => mul_le_mul_of_nonneg_left hi (pow_nonneg (Rates.ell_pos _).le _)

lemma equal {u v : Seq H} (h : Rapid n u.val v.val) (hn : Tendsto n U atTop) :
    image u = image v := by
  apply (image_eq _ _).mpr
  simpa only [pow_zero,one_mul] using h.limit hn 0

end Rapid
end Subthree.Ultra
