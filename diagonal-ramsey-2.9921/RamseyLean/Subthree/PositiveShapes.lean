import Subthree.ShapeFraction

/-! A single approximation for all factors on one side of zero. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def Within (a : ℝ) (l : Shapes) := ∀ p ∈ l, 0 ≤ p.1 ∧ p.2 ∈ Icc a 2

lemma sorted_approx {a : ℝ} {l : Shapes} (ha : a ≤ 2) (h : Within a l)
    (ho : List.Pairwise (fun p q => p.2 ≤ q.2) l) :
    Approx a 2 (remainder a l) := by
  induction l generalizing a with
  | nil =>
    have he : remainder a [] = (fun _ => 1) := by
      funext u
      simp [remainder,total,frac,packet]
    rw [he]
    exact Approx.one ha
  | cons p l ih =>
    obtain ⟨hp,hq,hb⟩ := h p List.mem_cons_self
    obtain ⟨he,hf⟩ := List.pairwise_cons.mp ho
    have hk : Within p.2 l := by
      intro q hq'
      have hg := h q (List.mem_cons_of_mem _ hq')
      exact ⟨hg.1,he q hq',hg.2.2⟩
    have hn := total_nonneg (l := p::l) fun q hq' => (h q hq').1
    rw [remainder_cons a p l hp]
    exact ((fractional (frac_range hn) hq).append (ih hb hk hf)).mul (Poles.power _ _)

def compareScale (p q : ℝ × ℝ) := decide (p.2 ≤ q.2)

lemma sorted_scales (l : Shapes) :
    List.Pairwise (fun p q => p.2 ≤ q.2) (l.mergeSort compareScale) := by
  have ht (p q r : ℝ × ℝ) : compareScale p q = true → compareScale q r = true →
      compareScale p r = true := by simp only [compareScale,decide_eq_true_eq]; exact le_trans
  have hc (p q : ℝ × ℝ) : (compareScale p q || compareScale q p) = true := by
    simpa [compareScale] using le_total p.2 q.2
  simpa only [compareScale,decide_eq_true_eq] using List.pairwise_mergeSort ht hc l

theorem positive_approx {l : Shapes} (h : Within 0 l) : Approx 0 2 (packet l) := by
  have hh := List.mergeSort_perm l compareScale
  have hw : Within 0 (l.mergeSort compareScale) := fun p hp => h p (hh.mem_iff.mp hp)
  have he : packet (l.mergeSort compareScale) = packet l := by
    funext u
    exact (hh.map (fun p => gamma p.1 p.2 u)).prod_eq
  have hk := sorted_approx (by norm_num) hw (sorted_scales l)
  rwa [remainder_zero,he] at hk


end Inverse

end Subthree.Marginal.Extreme
