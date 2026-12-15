import Subthree.RunAgainst

/-! When one row supplies a finite code and the other row supplies a bounded function of that code, the pairing costs at most one test per code. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {K H : I → W → W → ℝ} {d : ℝ}

lemma FactorBound.pattern {A : Type} [Fintype A] (h : FactorBound μ f g K d)
    (hf : ∀ i l, 0 ≤ f i l) (hg : ∀ i l, 0 ≤ g i l)
    (y : W → I → A) (P : W → I → A → ℝ)
    (hc : 0 < C) (hp : ∀ i l z, |P i l z| ≤ C) :
    |onHits μ f g (fun l i j => K l i j * P i l (y j l))| ≤
      ((Fintype.card A:ℝ) * C) * d := by
  let u := fun z i l => f i l * (P i l z / C)
  let v := fun z j l => if y j l = z then g j l else 0
  have hu (z i l) : |u z i l| ≤ f i l := by
    rw [show u z i l = f i l * (P i l z / C) from rfl,abs_mul,abs_of_nonneg (hf _ _),
      abs_div,abs_of_pos hc]
    exact mul_le_of_le_one_right (hf _ _) ((div_le_one hc).mpr (hp i l z))
  have hv (z j l) : |v z j l| ≤ g j l := by
    unfold v
    split
    · exact (abs_of_nonneg (hg _ _)).le
    rw [abs_zero]
    exact hg _ _
  have he : onHits μ f g (fun l i j => K l i j * P i l (y j l)) =
      ∑ z, C * onHits μ (u z) (v z) K := by
    simp only [onHits,← Weights.mean_scale,← mean_fin]
    congr 1
    funext w
    simp only [mul_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun z l =>
      C * (u z w.1 l * v z w.2 l * K l w.1 w.2))]
    refine sum_congr rfl fun l _ => ?_
    simp only [u,v,mul_ite,ite_mul,mul_zero,zero_mul,sum_ite_eq,mem_univ,ite_true]
    field_simp
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _z : A, C * d)
  · exact sum_le_sum fun z _ => by
      rw [abs_mul,abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (h _ _ (hu z) (hv z)) hc.le
  rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

end Subthree.Labels
