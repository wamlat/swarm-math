import Subthree.BlockProfile

/-! Eliminate the approximation hypothesis by taking a sufficiently
large block. A zero linear moment needs no added coordinates. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

namespace Append

lemma empty {d : ℝ} {p : Profile} (s : Selection p d) (hb : p.b = 0) :
    Fin.append p.θ (fun _ : Fin 0 => (0:ℝ)) ∈ Box.realized (p.n+0) d := by
  have he : Fin.append p.θ (fun _ : Fin 0 => (0:ℝ)) = p.θ := by
    funext i
    exact Fin.append_left _ _ i
  rw [he]
  have hp : (⟨p.n,0,p.θ,le_rfl,p.hθ⟩ : Profile) = p := by
    cases p
    simp only at hb
    subst_vars
    rfl
  refine ⟨p.hθ,?_⟩
  change Nonempty (Selection ⟨p.n,0,p.θ,le_rfl,p.hθ⟩ d)
  rw [hp]
  exact ⟨s⟩

lemma small_error {ε d b : ℝ} (hd : 0 < d) (hb : 0 < b) (he : 0 < ε) :
    ∃ k : ℕ, ∀ a : ℝ, d*b ≤ a + err k → 0 ≤ a/d ∧ b^2 ≤ (a/d)^2 + ε := by
  let δ := min (b/2) (ε/(2*b))
  have hδ : 0 < δ := by unfold δ; positivity
  have hb' : δ ≤ b/2 := min_le_left _ _
  have he' : δ * (2*b) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨k,hk⟩ := (Coupling.error_limit.eventually (gt_mem_nhds (mul_pos hd hδ))).exists
  change err k < d*δ at hk
  refine ⟨k,fun a ha => ?_⟩
  have hl : b-δ ≤ a/d := (le_div_iff₀ hd).mpr (by linarith)
  exact ⟨by linarith,by nlinarith only [he',sq_nonneg (b-a/d),mul_le_mul_of_nonneg_left hl hb.le]⟩

theorem replacement : Box.Replacement := by
  intro d hd p s ε he
  rcases p.hb.eq_or_lt with h|h
  · refine ⟨0,fun _ => 0,empty s h.symm,?_⟩
    simp [← h,he.le]
  obtain ⟨u,hu⟩ := rules s
  obtain ⟨k,hk⟩ := small_error hd.1 h he
  let G := Frame.standardFrame (p.n+(k+1))
  have hm := hu k G
  obtain ⟨hl,hv⟩ := hk _ (estimate hm)
  exact ⟨k+1,more k (gain G u/d),build hd.1 hm hl,by rwa [total]⟩

theorem balls (hc : Box.Necessary) : Balls gammaFamily :=
  Box.balls gamma_radial hc replacement

end Append
end Subthree.Regular
