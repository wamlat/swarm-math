import Subthree.MixerMoments

/-! The output uses only labels reached from an original slot,
so there are at most a constant times n squared active positions. -/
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

variable [DecidableEq J]

omit [Fintype J] in
lemma form_of_support {g : W → J → ℝ} {s : Finset J}
    (h : Family μ (fun w (l : s) => g w l) n k C)
    (hz : ∀ w j, j ∉ s → g w j = 0) : Form μ (rows μ g) n k C := by
  let e : ↥s ↪ J := Function.Embedding.subtype _
  refine ⟨↥s,inferInstance,e,_,h,?_⟩
  ext w j
  by_cases hj : j ∈ s
  · exact (read e (rows μ (fun w (l : s) => g w l)) w ⟨j,hj⟩).symm
  have he : ∀ l, e l ≠ j := fun l hl => hj (hl ▸ l.property)
  rw [outside e _ w he]
  simp [rows,hz w j hj]

theorem Mixer.form (h : Mixer A d) (hf : Family μ f n k C) :
    Form μ (Frob.rows μ f * A) n (k*(d+1)) (cost d C) := by
  choose s hs he using h.rows
  have hsize : (univ.biUnion s).card ≤ (k*(d+1))*n^2 := by
    apply (card_biUnion_le_card_mul _ _ d (fun i _ => hs i)).trans
    rw [card_univ]
    exact (Nat.mul_le_mul hf.size (Nat.le_succ d)).trans_eq (Nat.mul_right_comm _ _ _)
  rw [← mix_rows]
  refine form_of_support (h.truncate hf _ hsize) ?_
  intro w j hj
  apply sum_eq_zero
  intro i _
  rw [he i j (fun hij => hj (mem_biUnion.mpr ⟨i,mem_univ _,hij⟩)),mul_zero]

theorem Form.action {T : Matrix W J ℝ} (ht : Form μ T n k C)
    {R : Matrix J J ℝ} (hr : Mixer R d) :
    Form μ (T*R) n (k*(d+1)) (cost d C) := by
  obtain ⟨I,_,u,f,hf,rfl⟩ := ht
  have hm : Mixer (slot u * R) d := by
    refine ⟨thin_sample u hr.rows,thin_sample_back u hr.cols,?_,?_,?_⟩
    · exact fun i j => by rw [sample]; exact hr.nn _ _
    · intro i
      simp_rw [sample]
      exact hr.row _
    intro j
    simp_rw [sample]
    rw [← sum_map univ u (fun i => R i j)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hr.nn i j).trans
      (hr.col j)
  rw [Matrix.mul_assoc]
  exact hm.form hf

end Padded
end Subthree.Frob
