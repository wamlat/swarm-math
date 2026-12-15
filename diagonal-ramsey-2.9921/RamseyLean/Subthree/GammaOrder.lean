import Subthree.PositiveShapes

/-! Split the scale list into its two orientations and apply the
dominated limit. No sign hypothesis on finite spectra remains. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def plus (p : ℝ × ℝ) := (p.1,max p.2 0)
def minus (p : ℝ × ℝ) := (p.1,max (-p.2) 0)

lemma plus_ok {l : Shapes} (h : Legal l) : Within 0 (l.map plus) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨ha,hb⟩ := h q hq
  exact ⟨ha,le_max_right _ _,max_le (abs_le.mp hb).2 (by norm_num)⟩

lemma minus_ok {l : Shapes} (h : Legal l) : Within 0 (l.map minus) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨ha,hb⟩ := h q hq
  exact ⟨ha,le_max_right _ _,max_le (neg_le.mp (abs_le.mp hb).1) (by norm_num)⟩

lemma gamma_split (p : ℝ × ℝ) (u : ℝ) :
    gamma p.1 p.2 u = gamma (plus p).1 (plus p).2 u * gamma (minus p).1 (minus p).2 (-u) := by
  rcases le_total p.2 0 with h|h
  · simp [plus,minus,max_eq_right h,max_eq_left (neg_nonneg.mpr h),gamma,linear]
  simp [plus,minus,max_eq_left h,max_eq_right (neg_nonpos.mpr h),gamma,linear]

lemma packet_split (l : Shapes) :
    packet l = fun u => packet (l.map plus) u * packet (l.map minus) (-u) := by
  funext u
  induction l with
  | nil => simp [packet]
  | cons p l ih =>
    have he (q : ℝ × ℝ) (L : Shapes) (t : ℝ) :
        packet (q::L) t = gamma q.1 q.2 t * packet L t := by simp [packet]
    simp only [List.map_cons,he]
    rw [gamma_split p u,ih]
    ring

theorem gamma_order : GammaOrder := by
  intro s hs D hd l h
  rw [packet_split l]
  exact (positive_approx (plus_ok h)).good (positive_approx (minus_ok h)) hs hd

theorem signs : Kernel.Signs := gamma_order.signs


end Inverse

end Subthree.Marginal.Extreme
