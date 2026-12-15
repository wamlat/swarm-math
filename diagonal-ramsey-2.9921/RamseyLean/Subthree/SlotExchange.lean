import Subthree.Contraction

/-! Cancel two equal blocks of slots and interchange disjoint blocks. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
namespace Tensor

variable {A B C D P Q : Type}

lemma cancel_left (p : B ⊕ C ≃ A) (q : B ⊕ D ≃ A) (h : ∀ b, p (.inl b) = q (.inl b)) :
    ∃ r : D ≃ C, ∀ d, p (.inr (r d)) = q (.inr d) := by
  have ho (d : D) : ¬firstSide p (q (.inr d)) := by
    rintro ⟨b,hb⟩
    exact first_right q d ⟨b,(h b).symm.trans hb⟩
  choose r hr using fun d => (other_side p _).mp (ho d)
  have hi : Function.Injective r := by
    intro d e he
    exact Sum.inr.inj (q.injective ((hr d).symm.trans (by rw [he,hr])))
  have hs : Function.Surjective r := by
    intro c
    obtain ⟨b|d,hd⟩ := q.surjective (p (.inr c))
    · exact (first_right p c ⟨b,(h b).trans hd⟩).elim
    exact ⟨d,Sum.inr.inj (p.injective ((hr d).trans hd))⟩
  exact ⟨Equiv.ofBijective r ⟨hi,hs⟩,hr⟩

lemma exchange (p : B ⊕ C ≃ A) (u : D ⊕ P ≃ A) (q : B ⊕ Q ≃ P)
    (h : ∀ b, p (.inl b) = u (.inr (q (.inl b)))) :
    ∃ r : D ⊕ Q ≃ C, (∀ d, p (.inr (r (.inl d))) = u (.inl d)) ∧
      ∀ z, p (.inr (r (.inr z))) = u (.inr (q (.inr z))) := by
  let e : B ⊕ (D ⊕ Q) ≃ A := (Equiv.sumAssoc B D Q).symm.trans
    ((Equiv.sumCongr (Equiv.sumComm B D) (Equiv.refl Q)).trans
      ((Equiv.sumAssoc D B Q).trans ((Equiv.sumCongr (Equiv.refl D) q).trans u)))
  obtain ⟨r,hr⟩ := cancel_left p e h
  exact ⟨r,fun d => hr (.inl d),fun z => hr (.inr z)⟩

def complete (j : B ↪ P) [DecidablePred (· ∈ Set.range j)] :
    B ⊕ {z : P // z ∉ Set.range j} ≃ P :=
  (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range j))

end Tensor
end Subthree.Frob
