import Subthree.SampleCriterion

/-! A uniform third moment suffices to remove the clipping from the table estimate. -/
noncomputable section
namespace Subthree.Frob.Tables
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Labels.Samples Cells
open Frob.Residual.Retain.Chaos (clipped clipped_mem)
open scoped Topology Classical
variable {W V L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)] [∀ i, Fintype (L i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {K : ∀ i, W i → V i → ℝ} {M a b ε : ℝ}

omit [∀ i, Fintype (W i)] [∀ i, Fintype (V i)] in
lemma unclip {x : ℝ} (hx : 0 ≤ x) (hM : 0 < M) (p : ℝ) :
    (x-p)^2 ≤ 2 * M⁻¹ * x^3 + 2*(clipped M x - p)^2 := by
  have ht : (x-clipped M x)^2 ≤ M⁻¹ * x^3 := by
    rw [clipped,max_eq_right (le_min hx hM.le)]
    rcases le_total x M with h|h
    · rw [min_eq_left h,sub_self]
      simpa using (by positivity : 0 ≤ M⁻¹*x^3)
    rw [min_eq_right h,← div_eq_inv_mul,le_div_iff₀ hM]
    apply le_trans _ (show x^2*M ≤ x^3 from
      (mul_le_mul_of_nonneg_left h (sq_nonneg x)).trans_eq (pow_succ _ _).symm)
    apply mul_le_mul_of_nonneg_right _ hM.le
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ hM.le) _
  nlinarith only [ht,sq_nonneg ((x-clipped M x)-(clipped M x-p))]

def compact (μ : ∀ i, Weights (W i)) (ν : ∀ i, Weights (V i))
    (K : ∀ i, W i → V i → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∃ P : Table W V M,
    ∀ᶠ i in U, risk (μ i) (ν i) (K i) (P.val i) < ε

theorem detects.compact (h : detects μ ν K)
    (hp : ∀ᶠ i in U, ∀ x y, 0 ≤ K i x y)
    (hb : ∀ᶠ i in U, (μ i).mean (fun x => (ν i).mean (fun y => (K i x y)^3)) ≤ b) :
    Tables.compact μ ν K := by
  intro ε he
  have ht : Tendsto (fun M : ℝ => 2*M⁻¹*b) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (tendsto_inv_atTop_zero.const_mul (2:ℝ)).mul_const b
  obtain ⟨M,hm,hc⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually (gt_mem_nhds (half_pos he)))).exists
  obtain ⟨P,hP⟩ := h.approximate hm.le (by positivity : 0 < ε/4)
  refine ⟨M,hm.le,P,?_⟩
  filter_upwards [hP,hp,hb] with i hi hh hu
  have hl := (μ i).mean_mono fun x =>
    (ν i).mean_mono fun y => unclip (hh x y) hm (P.val i x y)
  simp only [Weights.mean_add,Weights.mean_scale] at hl
  apply hl.trans_lt
  unfold cost Samples.risk Samples.capped at hi
  linarith only [hi,hc,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*M⁻¹)]

end Subthree.Frob.Tables
