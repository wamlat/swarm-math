import Subthree.MatchedSum

/-! Any two prescribed slots leave at least one of four consecutive copies untouched. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
namespace Tensor

variable {A B C D P Q : Type}

abbrev Eight := Bool × Quad.Four

lemma untouched (p : Bool ⊕ A ≃ Eight) :
    ∃ c : Quad.Four, ∃ j : Bool ↪ Bool × Rest c,
      ∀ b, p (.inl b) = isolate (Equiv.refl Eight) c (.inr (j b)) := by
  let f := fun b => (p (.inl b)).2
  have hn : ¬Function.Surjective f := by
    intro h
    have ht := Fintype.card_le_of_surjective f h
    simp [Quad.Four] at ht
  obtain ⟨c,hc⟩ := not_forall.mp hn
  let g : Bool → Bool × Rest c :=
    fun b => ((p (.inl b)).1,⟨f b,fun h => hc ⟨b,h⟩⟩)
  have he (b : Bool) : p (.inl b) = isolate (Equiv.refl Eight) c (.inr (g b)) := rfl
  have hi : Function.Injective g := by
    intro a b h
    exact Sum.inl.inj (p.injective ((he a).trans (by rw [h,← he])))
  exact ⟨c,⟨g,hi⟩,he⟩

def fourthSum (m : ℝ) (X : L → Vec (Bool → I)) : Vec (Eight → I) :=
  m⁻¹ • ∑ l, copies (Equiv.refl Eight) (X l)

omit [Fintype I] in
lemma fourth_split (m : ℝ) (X : L → Vec (Bool → I)) (c : Quad.Four) :
    fourthSum m X = m⁻¹ • ∑ l, box (glue (isolate (Equiv.refl Eight) c) I) (X l)
        (copies (Equiv.refl (Bool × Rest c)) (X l)) := by
  unfold fourthSum
  exact congrArg (m⁻¹ • ·) (sum_congr rfl fun l _ => copies_split _ c _)

lemma Frame.fourth_bound {X : L → Vec (Bool → I)} (hx : Frame X) (m : ℝ) :
    ‖fourthSum m X‖^2 ≤ (m⁻¹)^2 * Fintype.card L := by
  rw [fourth_split _ _ Quad.p₀, norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (hx.sum_boxes _ _).trans ?_
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
    (sum_le_sum (s := (univ : Finset L)) (f := fun l =>
      ‖copies (Equiv.refl (Bool × Rest Quad.p₀)) (X l)‖^2) (g := fun _ => (1:ℝ)) fun l _ => by
      rw [copies_norm]
      exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (hx.norm l)))

end Tensor
end Subthree.Frob
