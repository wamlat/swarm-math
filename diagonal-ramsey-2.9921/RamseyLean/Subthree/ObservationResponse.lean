import Subthree.OptimalObservation

/-! A randomized auxiliary draw is dominated by one deterministic
choice of its value per row. Thus the entropy comparison needs no
independent source of randomness. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Ent
open scoped Topology

namespace Observe
variable {W L B : Type} [Fintype W] [DecidableEq W] [Fintype L] [Fintype B]
  {μ : Weights W} {z w : W → W} {f g : W → ℝ}

variable {p : W → Weights L} {τ : ℝ} {r : W → W}

lemma attainable (ρ : Weights B) (v : B → ℝ) : ∃ b, ρ.mean v ≤ v b := by
  have h : (univ : Finset B).Nonempty := by
    by_contra! he
    have ht := ρ.total
    rw [he,sum_empty] at ht
    norm_num at ht
  obtain ⟨b,_,hb⟩ := univ.exists_max_image v h
  exact ⟨b,ρ.mean_le fun i => hb i (mem_univ _)⟩

def gainAt (u v : Weights L) (a : L → ℝ) := ∑ l, a l * (u.mass l-v.mass l)

lemma gain_bound (u v : Weights L) {a : L → ℝ} (ha : ∀ l, |a l| ≤ 1) :
    gainAt u v a ≤ distance u v := by
  apply sum_le_sum
  intro l _
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (ha _)

lemma gain_known (μ : Weights W) (p q : W → Weights L) {a : W → L → ℝ} (ha : Known w a) :
    μ.mean (fun i => gainAt (p i) (q i) (a i)) =
      μ.mean (fun i => gainAt (predict μ w p i) (q i) (a i)) := by
  simp only [gainAt,Labels.mean_fin,mul_sub,Weights.mean_sub]
  apply sum_congr rfl
  intro l _
  have h : Known w (fun i => a i l) := fun i j ht => congrFun (ha i j ht) _
  exact congrArg (fun x => x - μ.mean (fun i => a i l * (q i).mass l))
    (h.test μ (fun i => (p i).mass l)).symm

theorem Optimal.response (ho : Optimal μ p τ r z) (g : W → Weights B)
    {a : W → B → L → ℝ} (hz : Known z a) (ha : ∀ i b l, |a i b l| ≤ 1) :
    μ.mean (fun i => (g i).mean (fun b => gainAt (p i) (predict μ z p i) (a i b))) ≤
      √(4*(τ*log (Fintype.card B))) := by
  choose b hb using fun i => attainable (g i)
    (fun b => gainAt (p i) (predict μ z p i) (a i b))
  have h : Known (join z b) (fun i => a i (b i)) := by
    intro i j he
    obtain ⟨hu,hv⟩ := (join_iff _ _ _ _).mp he
    dsimp only
    rw [hz i j hu,hv]
  apply (μ.mean_mono hb).trans
  rw [gain_known μ p (predict μ z p) h]
  exact (μ.mean_mono (fun i => gain_bound _ _ (ha i (b i)))).trans (ho.stable b)

end Observe
end Subthree
