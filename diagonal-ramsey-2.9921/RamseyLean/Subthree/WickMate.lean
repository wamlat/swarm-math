import Subthree.CellAutomatic

/-! A pairing is recorded by the partner of every slot, independently of pair labels and orientations. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}

def mate (e : Bool × D ≃ A) (a : A) := e (!(e.symm a).1,(e.symm a).2)

lemma partner (e : Bool × D ≃ A) (b : Bool) (d : D) :
    mate e (e (b,d)) = e (!b,d) := by simp [mate]

lemma mate_ne (e : Bool × D ≃ A) (a : A) : mate e a ≠ a := by
  obtain ⟨⟨b,d⟩,rfl⟩ := e.surjective a
  rw [partner]
  cases b <;> simp

lemma mate_mate (e : Bool × D ≃ A) (a : A) : mate e (mate e a) = a := by
  obtain ⟨⟨b,d⟩,rfl⟩ := e.surjective a
  simp only [partner,Bool.not_not]

lemma different (e : Bool × D ≃ A) (g : Bool × B ≃ A) (h : mate e ≠ mate g) :
    ∃ d : D, (g.symm (e (true,d))).2 ≠ (g.symm (e (false,d))).2 := by
  by_contra! he
  apply h
  funext a
  obtain ⟨⟨t,d⟩,rfl⟩ := e.surjective a
  have hx : (g.symm (e (true,d))).1 ≠ (g.symm (e (false,d))).1 := by
    intro hu
    have := e.injective (g.symm.injective (Prod.ext hu (he d)))
    simp at this
  apply g.symm.injective
  rw [partner,mate,g.symm_apply_apply]
  apply Prod.ext
  · revert hx
    cases t <;> simp only [Bool.not_false,Bool.not_true] <;> cases (g.symm (e (true,d))).1 <;> cases (g.symm (e (false,d))).1 <;> decide
  cases t
  · exact he d
  exact (he d).symm


end Wick

end Subthree.Frob
