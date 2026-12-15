import Subthree.ContractExchange

/-! Bessel's inequality on an untouched block bounds a sum of contractions. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
namespace Tensor

variable {A B C D P Q : Type}

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

lemma Frame.contract_sum (p : B ⊕ C ≃ A) (u : D ⊕ P ≃ A) (q : B ⊕ Q ≃ P)
    (h : ∀ b, p (.inl b) = u (.inr (q (.inl b))))
    {X : L → Vec (D → I)} (hx : Frame X) (Y : L → Vec (P → I))
    (H : Vec (B → I)) (V : Vec (C → I)) :
    ⟪∑ l, box (glue u I) (X l) (Y l),box (glue p I) H V⟫^2 ≤
      (∑ l, ‖contract (glue q I) H (Y l)‖^2) * ‖V‖^2 := by
  obtain ⟨r,g,f⟩ := exchange p u q h
  let Z := fun l => contract (glue q I) H (Y l)
  have he : ⟪∑ l, box (glue u I) (X l) (Y l),box (glue p I) H V⟫ =
      ⟪∑ l, X l * (Z l)ᵀ, flat (glue r I) V⟫ := by
    rw [sum_inner,sum_inner]
    exact sum_congr rfl fun l _ => exchange_inner p u q r h g f (X l) (Y l) H V
  rw [he,← sq_abs]
  have hb := norm_inner_le_norm (𝕜 := ℝ) (∑ l, X l * (Z l)ᵀ) (flat (glue r I) V)
  rw [Real.norm_eq_abs,flat_norm] at hb
  refine (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (hx.sum_dyad Z) (sq_nonneg _)

lemma Frame.pulled {X : L → Vec J} (hx : Frame X) (e : I ≃ J) :
    Frame (fun l => pull e (X l)) := by
  intro y
  have he : pull e (pull e.symm y) = y := by
    ext i
    simp [pull,vec]
  have hb := hx (pull e.symm y)
  simp only [← pull_inner e (X _) (pull e.symm y),he,pull_norm] at hb
  exact hb

end Tensor
end Subthree.Frob
