import Subthree.SupportRank

/-! Strong convergence from bounded, increasing squared norms and
a difference inequality. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def step (m : ℕ) : ℝ := (1/2:ℝ)^m

lemma step_pos (m : ℕ) : 0 < step m := by unfold step; positivity

lemma step_le {m l : ℕ} (h : m ≤ l) : step l ≤ step m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma step_twice (m : ℕ) : 2*step (m+1) = step m := by
  unfold step
  rw [pow_succ]
  ring

lemma step_limit : Tendsto step atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

variable {G : Type} [NormedAddCommGroup G] [CompleteSpace G]

omit [CompleteSpace G] in
lemma increment_cauchy {u : ℕ → G} {C : ℝ} (hu : ∀ m, ‖u m‖ ≤ C)
    (hi : ∀ m l, m ≤ l → ‖u l-u m‖^2 ≤ ‖u l‖^2 - ‖u m‖^2) :
    CauchySeq u := by
  let f m := ‖u m‖^2
  have ht : Monotone f := fun m l h =>
    sub_nonneg.mp ((sq_nonneg _).trans (hi m l h))
  have hb : BddAbove (Set.range f) :=
    ⟨C^2,Set.forall_mem_range.mpr fun m => pow_le_pow_left₀ (norm_nonneg _) (hu m) 2⟩
  rw [Metric.cauchySeq_iff']
  intro ε he
  obtain ⟨N,hN⟩ := ((tendsto_atTop_ciSup ht hb).eventually
    (lt_mem_nhds (sub_lt_self (iSup f) (pow_pos he 2)))).exists
  refine ⟨N,fun m hm => ?_⟩
  rw [dist_eq_norm]
  have h : ‖u m-u N‖^2 < ε^2 :=
    (hi N m hm).trans_lt (by change f m - f N < ε^2; linarith only [hN,le_ciSup hb m])
  nlinarith only [he,h,norm_nonneg (u m-u N)]

theorem cutoff_limit {u v : ℕ → G} {C : ℝ} (hu : ∀ m, ‖u m‖ ≤ C)
    (hi : ∀ m l, m ≤ l → ‖u l-u m‖^2 ≤ ‖u l‖^2 - ‖u m‖^2)
    (hv : ∀ m, ‖u (m+1)-v (m+1)‖^2 ≤ 4*‖u (m+1)-u m‖^2) :
    ∃ x : G, Tendsto u atTop (𝓝 x) ∧ Tendsto v atTop (𝓝 x) := by
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (increment_cauchy hu hi)
  have hy := (tendsto_add_atTop_iff_nat 1).mpr hx
  have hz := (((hy.sub hx).norm.pow 2).const_mul 4)
  simp only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero] at hz
  have he : Tendsto (fun m => ‖u (m+1)-v (m+1)‖^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hv)
  have hl : Tendsto (fun m => u (m+1)-v (m+1)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using he.sqrt
  refine ⟨x,hx,(tendsto_add_atTop_iff_nat 1).mp ?_⟩
  simpa only [sub_sub_cancel,sub_zero] using hy.sub hl

end Subthree.Frob
