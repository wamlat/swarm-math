import Subthree.PredictionNuclear

/-! Weak convergence after projection. Uniform Hilbert norm bounds
allow testing only on operators with a fixed operator bound. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

theorem weak_zero {x : ℕ → Space (Mats I J)} {C : ℝ} (hx : ∀ m, ‖x m‖ ≤ C)
    (h : ∀ z ∈ ops n I J, Tendsto (fun m => ⟪x m,z⟫) atTop (𝓝 0))
    (w : Space (Mats I J)) : Tendsto (fun m => ⟪project n (x m),w⟫) atTop (𝓝 0) := by
  have hc := (norm_nonneg _).trans (hx 0)
  have hw : project n w ∈ closure (ops n I J : Set (Space (Mats I J))) :=
    ((stable n I J).orthogonalProjectionOnto w).property
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp hw (ε/2/(C+1)) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at hd
  filter_upwards [Metric.tendsto_nhds.mp (h z hz) (ε/2) (half_pos he)] with m hm
  apply lt_of_le_of_lt (dist_triangle _ ⟪x m,z⟫ _)
  rw [project_inner,dist_eq_norm,← inner_sub_right]
  have h₁ : ‖⟪x m,project n w-z⟫‖ < ε/2 := by
    apply (norm_inner_le_norm _ _).trans_lt
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ((hx m).trans (le_add_of_nonneg_right zero_le_one))
      (norm_nonneg _)).trans_lt hd
  exact (add_lt_add h₁ hm).trans_eq (add_halves _)

theorem weak_to {x : ℕ → Space (Mats I J)} {v : Space (Mats I J)} {C : ℝ}
    (hx : ∀ m, ‖x m‖ ≤ C) (h : ∀ z ∈ ops n I J,
      Tendsto (fun m => ⟪x m,z⟫) atTop (𝓝 ⟪v,z⟫))
    (w : Space (Mats I J)) :
    Tendsto (fun m => ⟪project n (x m),w⟫) atTop (𝓝 ⟪project n v,w⟫) := by
  have ha (m : ℕ) : ‖x m-v‖ ≤ C+‖v‖ :=
    (norm_sub_le _ _).trans (add_le_add (hx m) le_rfl)
  have hb : ∀ z ∈ ops n I J, Tendsto (fun m => ⟪x m-v,z⟫) atTop (𝓝 0) := by
    intro z hz
    simpa only [inner_sub_left,sub_self] using (h z hz).sub_const ⟪v,z⟫
  have ht := weak_zero ha hb w
  simp only [map_sub,inner_sub_left] at ht
  simpa only [zero_add,sub_add_cancel] using ht.add_const ⟪project n v,w⟫

end Subthree.Frob
