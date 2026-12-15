import Subthree.RowCoverage

/-! A certificate is shared by all tilt values of the same row.
The bounds in the certificate are tested separately at each tilt. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

theorem test_one {p : Q} {ps : List Point} {w j : ℕ} (hc : common p ps = true)
    (h : testSmall p ps w j = true) {z : Point} (hz : z ∈ ps) :
    ∃ y : ℝ, 0 < y ∧ z.Fits (scale (j+1))
      ((gammaFamily (j+1) (by omega)).line z.p.v y / z.p.v) := by
  obtain ⟨ho,hp⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc z hz)
  obtain ⟨ha,hb,_,_⟩ := z.range ho
  simp only [testSmall,Bool.and_eq_true] at h
  have he := Q.eq_iff.mp hp
  rw [he] at ha hb ⊢
  have hh := h.1
  simp only [tangent,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hy := half_pos (val_pos hh.1.1.1)
  have hm : 0 < j+1 := by omega
  have hi := (gammaFamily _ hm).theta_pos (p := p.v) ⟨ha,hb⟩
  have hu : (scale (j+1))^2 = ((2:ℕ):ℝ)/((j+1:ℕ):ℝ) := by rw [scale_sq hm,Nat.cast_ofNat]
  exact ⟨_,hy,z.smaller (hi.le.trans ((gammaFamily _ hm).tangent ⟨ha,hb⟩ hy))
    (line_bound hm ha h.1) (check_sound hu (List.all_eq_true.mp h.2 z hz))⟩

theorem small_sound (h : Complete small 0 1324) : Covered (fun p => p.Small gammaFamily) := by
  intro i hi z hz m hm hm'
  obtain ⟨w,hw⟩ := h i (Nat.zero_le _) hi
  unfold small at hw
  cases hr : row i with
  | nil => simp [hr] at hz
  | cons a ps =>
    rw [hr] at hw hz
    obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp hw
    cases m with
    | zero => omega
    | succ j =>
      exact test_one hc (List.all_eq_true.mp ht j (List.mem_range.mpr (by omega))) hz

end Enclose
end Subthree.Regular
