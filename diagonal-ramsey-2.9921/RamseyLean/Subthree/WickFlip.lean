import Subthree.WickAlignment

/-! Reindexing and reversing any chosen pairs preserves the partner map. Their two parameters can be read back. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}

variable (g : Bool × B ≃ A) (q : D ≃ B) (v : D → Bool)

def twist : Bool × D ≃ Bool × B where
  toFun p := (xor p.1 (v p.2),q p.2)
  invFun p := (xor p.1 (v (q.symm p.2)),q.symm p.2)
  left_inv := by
    rintro ⟨b,d⟩
    simp only [Equiv.symm_apply_apply]
    cases b <;> cases v d <;> rfl
  right_inv := by
    rintro ⟨b,d⟩
    simp only [Equiv.apply_symm_apply]
    cases b <;> cases v (q.symm d) <;> rfl

def relabel : Bool × D ≃ A := (twist q v).trans g

lemma relabel_apply (t : Bool) (d : D) :
    relabel g q v (t,d) = g (xor t (v d),q d) := rfl

lemma relabel_mate : mate (relabel g q v) = mate g := by
  funext a
  obtain ⟨⟨b,d⟩,rfl⟩ := (relabel g q v).surjective a
  rw [partner,relabel_apply,relabel_apply,partner]
  cases b <;> cases v d <;> rfl

lemma relabel_surj (e : Bool × D ≃ A) (h : mate e = mate g) :
    relabel g (align e g h) (turn e g) = e := by
  ext ⟨t,d⟩
  exact (aligned e g h t d).symm

lemma relabel_idx : idx (relabel g q v) g = q := by
  funext d
  simp [idx,relabel_apply]

lemma relabel_turn : turn (relabel g q v) g = v := by
  funext d
  simp [turn,relabel_apply]


end Wick

end Subthree.Frob
