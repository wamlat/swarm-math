import Subthree.ObservationResponse

/-! The total conditional departure from independence, tested against
the signs of the individual differences. The same observation works
for every auxiliary kernel g. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Ent
open scoped Topology

namespace Observe
variable {W L B : Type} [Fintype W] [DecidableEq W] [Fintype L] [Fintype B]
  {μ : Weights W} {z w : W → W} {f g : W → ℝ}

variable {p : W → Weights L} {τ : ℝ} {r : W → W}

def diff (μ : Weights W) (z : W → W) (p : W → Weights L) (g : W → Weights B)
    (i : W) (b : B) (l : L) :=
  project μ z (fun j => (g j).mass b * (p j).mass l) i -
    (predict μ z g i).mass b * (predict μ z p i).mass l

lemma diff_known (μ : Weights W) (z : W → W) (p : W → Weights L) (g : W → Weights B) :
    Known z (diff μ z p g) := by
  intro i j he
  funext b l
  rw [diff,diff,project_known μ z _ i j he,predict_known μ z g i j he,
    predict_known μ z p i j he]

lemma test_diff (μ : Weights W) (p : W → Weights L) (g : W → Weights B)
    {a : W → ℝ} (ha : Known z a) (b : B) (l : L) :
    μ.mean (fun i => a i * diff μ z p g i b l) =
      μ.mean (fun i => (g i).mass b * (a i * ((p i).mass l - (predict μ z p i).mass l))) := by
  have hk : Known z (fun i => a i * (predict μ z p i).mass l) := by
    intro i j he
    dsimp only
    rw [ha i j he,predict_known μ z p i j he]
  have hv := hk.test μ (fun i => (g i).mass b)
  have hs (i) : a i * diff μ z p g i b l =
      a i * project μ z (fun j => (g j).mass b*(p j).mass l) i -
      (a i * (predict μ z p i).mass l) * project μ z (fun j => (g j).mass b) i := by
    unfold diff
    rw [prediction μ z g]
    ring
  simp_rw [hs]
  rw [Weights.mean_sub,ha.test,hv,← Weights.mean_sub]
  congr 1
  funext i
  ring

def signOf (x : ℝ) := if 0 ≤ x then (1:ℝ) else -1

lemma sign_abs (x : ℝ) : signOf x * x = |x| := by
  unfold signOf
  split
  · rw [one_mul,abs_of_nonneg ‹_›]
  rename_i h
  rw [neg_one_mul,abs_of_neg (not_le.mp h)]

theorem Optimal.pair (ho : Optimal μ p τ r z) (g : W → Weights B) :
    μ.mean (fun i => ∑ b, ∑ l, |diff μ z p g i b l|) ≤
      √(4*(τ*log (Fintype.card B))) := by
  let a := fun i b l => signOf (diff μ z p g i b l)
  have hz : Known z a := by
    intro i j h
    unfold a
    rw [diff_known μ z p g i j h]
  have ha (i b l) : |a i b l| ≤ 1 := by unfold a signOf; split <;> norm_num
  apply le_trans _ (ho.response g hz ha)
  change _ ≤ μ.mean (fun i => ∑ b, (g i).mass b * gainAt (p i) (predict μ z p i) (a i b))
  simp only [gainAt,mul_sum,Labels.mean_fin]
  apply le_of_eq
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro l _
  have hk : Known z (fun i => a i b l) := fun i j h => congrFun (congrFun (hz i j h) b) l
  simpa only [a,sign_abs] using test_diff μ p g hk b l

end Observe
end Subthree
