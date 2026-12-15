import Subthree.BlockSelector

/-! Second moment recovered in the exchangeable block. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

open ProbabilityTheory Finset GammaLaw Coupling
namespace Append
variable {n k : ℕ} (G : Frame (n+(k+1))) (r : Rule (State n))

def T (w : G.Ω) := scaleAt (scale (k+1)) (rad G w)
def gain := ∫ w, H G r w * T G w ∂G.μ

lemma scale_card (k : ℕ) : scale (k+1) ^ 2 * ((k+1:ℕ):ℝ) = 2 := by
  rw [scale_sq (Nat.succ_pos _),div_mul_cancel₀ _ (by positivity)]

lemma alpha_pos (k : ℕ) : 0 < scale (k+1) := by unfold scale; positivity

lemma linearize (w : G.Ω) :
    H G r w * T G w = (scale (k+1)/2) *
      ∑ i : Fin (k+1), H G r w * G.U (Fin.natAdd n i) w := by
  have h := alpha_pos k
  rw [← Finset.mul_sum]
  simp only [T,rad,radius,parts,Frame.block,Frame.U,Finset.sum_sub_distrib,
    Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,scaleAt]
  field_simp
  linarith only [congrArg (H G r w * ·) (scale_card k)]

lemma finite_gain : Integrable (fun w => H G r w * T G w) G.μ := by
  simp_rw [linearize]
  exact (integrable_finsetSum _ (fun i _ => mul_U G r (Fin.natAdd n i))).const_mul _

theorem recover_coord (i : Fin (k+1)) : cross G r i = scale (k+1)*gain G r := by
  unfold gain
  simp_rw [linearize]
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => mul_U G r (Fin.natAdd n j))]
  change cross G r i = scale (k+1) * (scale (k+1) / 2 * ∑ j, cross G r j)
  rw [Finset.sum_congr rfl (fun j _ => exchange G r j i),Finset.sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  linarith only [congrArg (· * cross G r i) (scale_card k)]

def err (k : ℕ) := ∫ x, gap k x ∂gammaMeasure (shape k) 1

lemma finite_gap : Integrable (fun w => gap k (rad G w)) G.μ := by
  have h := gap_finite k
  rw [← rad_law G,integrable_map_measure (gap_measurable k).aestronglyMeasurable
    (rad_meas G).aemeasurable] at h
  exact h

lemma integral_gap : (∫ w, gap k (rad G w) ∂G.μ) = err k := by
  rw [err,← rad_law G,integral_map (rad_meas G).aemeasurable
    (gap_measurable k).aestronglyMeasurable]

lemma T_meas : Measurable (T G) := by
  have := rad_meas G
  unfold T scaleAt
  fun_prop

theorem lower : (∫ w, H G r w * (sample G w).2 ∂G.μ) ≤ gain G r + err k := by
  have hl (w : G.Ω) :
      |H G r w * (sample G w).2 - H G r w * T G w| ≤ gap k (rad G w) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (bound G r w).1,abs_sub_comm]
    exact mul_le_of_le_one_left (abs_nonneg _) (bound G r w).2
  have hi : Integrable (fun w => H G r w * (sample G w).2 - H G r w * T G w) G.μ := by
    have hH := measurable_H G r
    have hT := T_meas G
    have hX := sample_meas G
    refine (finite_gap G).mono' ((hH.mul hX.snd).sub (hH.mul hT)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    exact hl w
  have hi' : Integrable (fun w => H G r w * (sample G w).2) G.μ := by
    simpa only [Pi.add_def,sub_add_cancel] using hi.add (finite_gain G r)
  have hm := integral_mono hi (finite_gap G) (fun w => (le_abs_self _).trans (hl w))
  rw [integral_sub hi' (finite_gain G r),integral_gap] at hm
  exact sub_le_iff_le_add'.mp hm

lemma estimate {p : Profile} {d : ℝ} {F : Frame (p.n+(k+1))} {u : Rule (State p.n)}
    (hm : Matches (p := p) F u d) : d*p.b ≤ gain F u + err k := by
  have hh := hm 0 1 (fun _ => 0)
  simp only [action,one_mul,zero_mul,zero_add,Finset.sum_const_zero,add_zero] at hh
  exact hh.symm.trans_le (lower F u)

end Append
end Subthree.Regular
