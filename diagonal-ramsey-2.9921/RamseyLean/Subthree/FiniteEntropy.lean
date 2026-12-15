import Subthree.FiniteProjection

/-! Entropy of a finite prediction. Refinement decreases the entropy
by exactly the mean relative entropy of the refined predictions. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Ent
open scoped Topology

namespace Observe
variable {W L B : Type} [Fintype W] [DecidableEq W] [Fintype L] [Fintype B]
  {μ : Weights W} {z w : W → W} {f g : W → ℝ}

def cross (p q : Weights L) := p.mean (fun l => -log (q.mass l))
def entropy (p : Weights L) := cross p p

lemma entropy_nn (p : Weights L) : 0 ≤ entropy p :=
  p.mean_nonneg fun l => neg_nonneg.mpr (log_nonpos (p.nonneg l) (p.mass_le_one l))

lemma entropy_support {p : Weights L} {S : Finset L} (hs : p.carried S) :
    entropy p ≤ log S.card := by
  have hp := Weights.carried_card hs
  have he : log S.card - entropy p = p.mean (Tails.J p S) := by
    rw [← p.mean_const (log S.card),entropy,cross,← Weights.mean_sub]
    exact eq_mean p fun l hl => by
      rw [Tails.J,Real.log_mul hp.ne' hl.ne',sub_neg_eq_add]
  exact sub_nonneg.mp (he.trans_ge (uniform_nonneg hs))

lemma entropy_le (p : Weights L) : entropy p ≤ log (Fintype.card L) := by
  have hs : p.carried univ := by intro l hl; exact False.elim (hl (mem_univ l))
  simpa only [card_univ] using entropy_support hs

lemma kl_cross (p q : Weights L) : KL p q = cross p q - entropy p := by
  rw [entropy,cross,cross,← Weights.mean_sub]
  unfold KL
  simp only [sub_neg_eq_add,neg_add_eq_sub]

def risk (μ : Weights W) (p : W → Weights L) (z : W → W) :=
  μ.mean (fun i => entropy (predict μ z p i))

lemma risk_nn (μ : Weights W) (p : W → Weights L) (z : W → W) :
    0 ≤ risk μ p z := μ.mean_nonneg fun _ => entropy_nn _

lemma risk_le (μ : Weights W) (p : W → Weights L) (z : W → W) :
    risk μ p z ≤ log (Fintype.card L) := μ.mean_le fun _ => entropy_le _

lemma cross_preserved {q : W → Weights L} (hq : Known z q) (μ : Weights W)
    (p : W → Weights L) :
    μ.mean (fun i => cross (predict μ z p i) (q i)) =
      μ.mean (fun i => cross (p i) (q i)) := by
  simp only [cross,Weights.mean, mul_sum]
  rw [sum_comm,sum_comm (s := (univ : Finset W)) (t := (univ : Finset L))
    (f := fun i l => μ.mass i * ((p i).mass l * -log ((q i).mass l)))]
  apply sum_congr rfl
  intro l _
  have hv : Known z (fun i => -log ((q i).mass l)) := by intro i j h; dsimp only; rw [hq i j h]
  simpa only [Weights.mean,prediction,mul_comm (-log _)] using
    hv.test μ (fun i => (p i).mass l)

theorem drop (μ : Weights W) (p : W → Weights L) (hw : Refines w z) :
    μ.mean (fun i => KL (predict μ w p i) (predict μ z p i)) =
      risk μ p z - risk μ p w := by
  simp only [kl_cross,Weights.mean_sub,risk]
  rw [cross_preserved ((predict_known μ z p).finer hw),← cross_preserved (predict_known μ z p)]
  rfl

def pushed (μ : Weights W) (z : W → W) : Weights W where
  mass l := μ.mean fun i => if z i = l then 1 else 0
  nonneg _ := μ.mean_nonneg fun _ => by split <;> norm_num
  total := by
    rw [← Labels.mean_fin μ univ (fun i l => if z i = l then 1 else 0)]
    simp [Weights.mean_const]

lemma pushed_weight (μ : Weights W) (z : W → W) (i : W) :
    (pushed μ z).mass (z i) = weight μ z i := by
  simp [pushed,Weights.mean,weight,part,sum_filter]

lemma pushed_mean (μ : Weights W) (z : W → W) (g : W → ℝ) :
    (pushed μ z).mean g = μ.mean (fun i => g (z i)) := by
  change (∑ l, (μ.mean fun i => if z i = l then 1 else 0) * g l) = _
  simp only [← Weights.mean_right,← Labels.mean_fin]
  simp

theorem information (μ : Weights W) (z : W → W) :
    μ.mean (fun i => -log (weight μ z i)) ≤ log (cells z).card := by
  have hs : (pushed μ z).carried (cells z) := by
    intro l hl
    have hn (i : W) : z i ≠ l := fun hi => hl (mem_image.mpr ⟨i,mem_univ i,hi⟩)
    simp [pushed,hn,Weights.mean_const]
  have h := entropy_support hs
  simpa only [entropy,cross,pushed_mean,pushed_weight] using h

end Observe
end Subthree
