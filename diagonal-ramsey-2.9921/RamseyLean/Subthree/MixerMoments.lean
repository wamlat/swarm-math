import Subthree.MixedLabels

/-! Short sums after mixing are dominated by sums of at most
(d+1)n original labels. This gives a single moment constant. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {n k m : ℕ} {C D : ℝ}

variable {A : Matrix I J ℝ} {d : ℕ} {f : W → I → ℝ}

def cost (d : ℕ) (C : ℝ) := ((d+1:ℕ):ℝ)*(((d+1:ℕ):ℝ)*C)

lemma cost_le (d : ℕ) (hc : 0 ≤ C) : C ≤ cost d C := by
  have hs : (1:ℝ) ≤ ((d+1:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left 1 d
  exact (le_mul_of_one_le_left hc hs).trans (le_mul_of_one_le_left (by positivity) hs)

namespace Mixer
variable (h : Mixer A d) (hf : Family μ f n k C)
include h hf

lemma tails : smallSums μ (mix f A) n (cost d C) := by
  classical
  intro S hs p hp
  obtain ⟨T,ht,hw⟩ := h.partial_bound hf S
  have hT : T.card ≤ (d+1)*n := ht.trans (by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul (Nat.le_succ _) hs)
  apply (μ.mean_mono fun w => pow_le_pow_left₀ (ps_nn (h.nonneg hf) S w) (hw w) p).trans
  apply (hf.tails.long hf.nonneg (Nat.succ_pos _) hT hp).trans
  have hs' : (1:ℝ) ≤ ((d+1:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left 1 d
  have hc := hf.constant
  rw [cost,mul_assoc ((d+1:ℕ):ℝ) (((d+1:ℕ):ℝ)*C),mul_pow ((d+1:ℕ):ℝ)]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hs' hp.ne') (by positivity)

lemma truncate (S : Finset J) (hs : S.card ≤ (k*(d+1))*n^2) :
    Family μ (fun w (j : S) => mix f A w j) n (k*(d+1)) (cost d C) := by
  let e : ↥S ↪ J := Function.Embedding.subtype _
  have hk := hf.width
  have hc := hf.constant
  refine ⟨hf.power,by positivity,hc.trans_le (cost_le _ hc.le),?_,
    fun w j => h.nonneg hf w j,fun w j => h.le_one hf w j,?_,?_,?_⟩
  · rwa [Fintype.card_coe]
  · exact fun j => (h.rare hf j).trans (div_le_div_of_nonneg_right (cost_le _ hc.le)
      (by positivity))
  · intro w
    rw [← sum_subtype S (fun _ => Iff.rfl) (mix f A w)]
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun j _ _ => h.nonneg hf w j)).trans
    exact (h.total hf w).trans (by
      exact_mod_cast Nat.mul_le_mul_right n (Nat.le_mul_of_pos_right k (Nat.succ_pos d)))
  intro T ht p hp
  have he := h.tails hf (T.map e) (by rwa [card_map]) p hp
  simp only [partialSum,sum_map] at he
  exact he

end Mixer
end Padded
end Subthree.Frob
