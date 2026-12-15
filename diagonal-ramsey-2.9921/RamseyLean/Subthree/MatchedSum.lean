import Subthree.MatchedCopy

/-! The contracted sum is bounded by the square norm of the testing pair for any matching copy. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
namespace Tensor

variable {A B C D P Q : Type}

variable [Fintype C] [DecidableEq C] [Fintype Q] [DecidableEq Q]

lemma Frame.matched {X : L → Vec (Bool → I)} (hx : Frame X)
    (q : Bool ⊕ Q ≃ Bool × C) (c : C) (h : ∀ a, (q (.inl a)).2 = c)
    (H : Vec (Bool → I)) :
    (∑ l, ‖contract (glue q I) H (copies (Equiv.refl (Bool × C)) (X l))‖^2) ≤ ‖H‖^2 := by
  obtain ⟨e,v,he,hv⟩ := within_copy q c h
  refine le_trans ?_ (hx.pulled (e.arrowCongr (Equiv.refl I)) H)
  refine sum_le_sum fun l _ => ?_
  rw [matched_split q c e v he hv,contract_box,norm_smul,pull_norm,copies_norm,
    mul_pow,Real.norm_eq_abs,sq_abs]
  apply mul_le_of_le_one_right (sq_nonneg _)
  exact pow_le_one₀ (by positivity)
    (pow_le_one₀ (norm_nonneg _) (hx.norm l))

lemma Frame.crossed {X : L → Vec (Bool → I)} (hx : Frame X)
    (q : Bool ⊕ Q ≃ Bool × C) (c : C) (H : Vec (Bool → I))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : Op (flat (splitBy (pl q (fun t => t.2 = c)) I) H) δ) :
    (∑ l, ‖contract (glue q I) H (copies (Equiv.refl (Bool × C)) (X l))‖^2) ≤
      Fintype.card L * δ^2 := by
  refine (sum_le_card_nsmul _ _ _ (fun l _ => ?_)).trans_eq (by rw [card_univ,nsmul_eq_mul])
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (contract_cross q (fun t => t.2 = c) H _
    (copies_factors (Equiv.refl (Bool × C)) c (X l)) hδ ha).trans ?_
  rw [copies_norm]
  exact mul_le_of_le_one_right hδ (pow_le_one₀ (norm_nonneg _) (hx.norm l))

end Tensor
end Subthree.Frob
