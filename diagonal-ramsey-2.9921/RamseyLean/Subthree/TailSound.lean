import Subthree.MeshBound
import Subthree.RowCoverage

/-! The large rank price conditions follow from the integer checks. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose


theorem test_interval {p : Q} {ps : List Point} {l u y : ℕ} (hc : common p ps = true)
    (hl : lowerEnd p l = true) (hu : upperEnd p u = true) (hy : height l y = true)
    (ht : (List.range 128).all (testTail p ps l u y) = true)
    {z : Point} (hz : z ∈ ps) : z.Tail normalBell := by
  obtain ⟨ho,hp⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc z hz)
  obtain ⟨ha,hb,_,_⟩ := z.range ho
  have he := Q.eq_iff.mp hp
  intro i hi
  rw [he] at ha hb ⊢
  have h := List.all_eq_true.mp ht i (List.mem_range.mpr hi)
  unfold testTail at h
  have hsq : (Mesh.hi i)^2 = ((↑((i+1)^2:ℕ)):ℝ) / ((↑(M^2:ℕ)):ℝ) := by
    simp only [hi_value,div_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have h₀ : p.v ∈ Set.Ioo (0:ℝ) 1 := ⟨ha,hb⟩
  exact z.smaller (bound_nn h₀ hi)
    (radius_bound h₀ (lower_real h₀ hl) (upper_real h₀ hu) hy i)
    (check_sound hsq (List.all_eq_true.mp h z hz))

theorem tail_sound (h : Complete tail 0 1324) : Covered (fun p => p.Tail normalBell) := by
  intro i hi z hz
  obtain ⟨w,hw⟩ := h i (Nat.zero_le _) hi
  cases hr : row i with
  | nil => simp [hr] at hz
  | cons a ps =>
    rw [hr] at hz
    simp only [tail,hr,Bool.and_eq_true] at hw
    obtain ⟨⟨⟨⟨hc,hl⟩,hu⟩,hy⟩,ht⟩ := hw
    exact test_interval hc hl hu hy ht hz

end Enclose
end Subthree.Regular
