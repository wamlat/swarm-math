import Subthree.ListSpace

/-! Concatenate two fractional lists. The constants depend only on
the two original bounds, including for the entire sequence of moments. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {n k m : ℕ} {C D : ℝ}

variable {f : W → I → ℝ} {g : W → K → ℝ}

def joinLists (f : W → I → ℝ) (g : W → K → ℝ) (i : W) : I ⊕ K → ℝ :=
  Sum.elim (f i) (g i)

omit [Fintype W] [Fintype I] [Fintype K] in
lemma partial_join (S : Finset (I ⊕ K)) (i : W) :
    partialSum (joinLists f g) S i =
      partialSum f S.toLeft i + partialSum g S.toRight i := by
  exact (congrArg (fun T => ∑ l ∈ T, joinLists f g i l) toLeft_disjSum_toRight.symm).trans
    (sum_disjSum _ _ _)

lemma join_tails (hf : Family μ f n k C) (hg : Family μ g n m D) :
    smallSums μ (joinLists f g) n (2*(C+D)) := by
  classical
  intro S hs p hp
  have hc := hf.constant
  have hd := hg.constant
  have ha := hf.tails _ (card_toLeft_le.trans hs) p hp
  have hb := hg.tails _ (card_toRight_le.trans hs) p hp
  simp_rw [partial_join]
  apply (μ.mean_mono (fun i => add_pow_le (ps_nn hf.nonneg _ i) (ps_nn hg.nonneg _ i) p)).trans
  rw [Weights.mean_scale,Weights.mean_add]
  have he : (C*p)^p ≤ ((C+D)*p)^p := by gcongr; linarith
  have hh : (D*p)^p ≤ ((C+D)*p)^p := by gcongr; linarith
  apply (mul_le_mul_of_nonneg_left (add_le_add (ha.trans he) (hb.trans hh))
    (by positivity : 0 ≤ (2:ℝ)^(p-1))).trans_eq
  rw [← two_mul,← mul_assoc,← pow_succ,Nat.sub_add_cancel hp,mul_assoc,mul_pow (2:ℝ)]

theorem join_family (hf : Family μ f n k C) (hg : Family μ g n m D) :
    Family μ (joinLists f g) n (k+m) (2*(C+D)) := by
  have hk := hf.width
  have hc := hf.constant
  have hd := hg.constant
  refine ⟨hf.power,by positivity,by positivity,?_,?_,?_,?_,?_,join_tails hf hg⟩
  · rw [Fintype.card_sum,add_mul]
    exact add_le_add hf.size hg.size
  · exact fun i => Sum.rec (hf.nonneg i) (hg.nonneg i)
  · exact fun i => Sum.rec (hf.one i) (hg.one i)
  · rintro (l|l)
    · exact (hf.rare l).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    exact (hg.rare l).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  intro i
  rw [Fintype.sum_sum_type,add_mul,Nat.cast_add]
  exact add_le_add (hf.length i) (hg.length i)

end Padded
end Subthree.Frob
