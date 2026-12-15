import Subthree.PointProduct

/-! Products of totals split into the diagonal and the ordered pairs of distinct points. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {f g : Space → ℝ}
variable {F G : Ω × (Fin k → Space) → ℝ}

lemma choices_two {I : Type} (T : Finset I) (u v : I → ℝ) :
    ∑ a ∈ choices T 2, u (a 0)*v (a 1) =
      ∑ p ∈ T.offDiag, u p.1*v p.2 := by
  apply sum_bij (fun a _ => (a 0,a 1))
  · intro a ha
    obtain ⟨hm,hi⟩ := mem_choices.mp ha
    exact mem_offDiag.mpr ⟨hm _,hm _,hi.ne (by decide : (0:Fin 2) ≠ 1)⟩
  · intro a _ b _ he
    funext i
    fin_cases i
    · exact congrArg Prod.fst he
    exact congrArg Prod.snd he
  · rintro ⟨i,j⟩ ht
    obtain ⟨hi,hj,hn⟩ := mem_offDiag.mp ht
    refine ⟨![i,j],mem_choices.mpr ⟨?_,?_⟩,rfl⟩
    · intro x
      fin_cases x
      · exact hi
      exact hj
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hn h).elim
    · exact (hn h.symm).elim
    · rfl
  exact fun _ _ => rfl

lemma pair_split {I : Type} (T : Finset I) (u v : I → ℝ) :
    (∑ i ∈ T, u i) * ∑ j ∈ T, v j =
      ∑ i ∈ T, u i * v i + ∑ a ∈ choices T 2, u (a 0) * v (a 1) := by
  have hd : Disjoint T.diag T.offDiag := by
    exact disjoint_left.mpr fun _ hx hy => (mem_offDiag.mp hy).2.2 (mem_diag.mp hx).2
  rw [choices_two,← sum_diag T (fun p => u p.1 * v p.2),
    ← sum_union hd,diag_union_offDiag,sum_product,sum_mul]
  simp_rw [mul_sum]

lemma Paths.total_mul (D : Paths Ω) (r : ℕ) (S : Set Space) (f g : Space → ℝ) (ω : Ω) :
    D.total r S f ω * D.total r S g ω =
      D.total r S (fun y => f y * g y) ω + D.stat r S (twoTest f g) ω :=
  pair_split _ (fun i => f (D.track i ω)) (fun i => g (D.track i ω))

end Subthree.Frob.Prefix
