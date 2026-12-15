import Subthree.WickMate

/-! Two enumerations of the same partners differ only by an equivalence of the pair indices and independent Boolean flips. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}

variable (e : Bool × D ≃ A) (g : Bool × B ≃ A)

def idx (d : D) := (g.symm (e (false,d))).2
def turn (d : D) := (g.symm (e (false,d))).1

lemma read (h : mate e = mate g) (t : Bool) (d : D) :
    g.symm (e (t,d)) = (xor t (turn e g d),idx e g d) := by
  cases t
  · simp [turn,idx]
  have he := congrFun h (e (false,d))
  rw [partner] at he
  change e (true,d) = _ at he
  rw [he,mate,g.symm_apply_apply]
  simp [turn,idx]

lemma idx_at (h : mate e = mate g) (x : Bool × D) :
    (g.symm (e x)).2 = idx e g x.2 := by
  obtain ⟨t,d⟩ := x
  rw [read e g h]

lemma idx_back (h : mate e = mate g) (d : D) : idx g e (idx e g d) = d := by
  unfold idx
  rw [← show (e.symm (g (g.symm (e (false,d))))).2 =
      (e.symm (g (false,(g.symm (e (false,d))).2))).2 from
      idx_at g e h.symm (g.symm (e (false,d)))]
  simp

def align (h : mate e = mate g) : D ≃ B :=
  ⟨idx e g,idx g e,idx_back e g h,idx_back g e h.symm⟩

lemma aligned (h : mate e = mate g) (t : Bool) (d : D) :
    e (t,d) = g (xor t (turn e g d),align e g h d) := by
  exact (g.apply_symm_apply (e (t,d))).symm.trans (congrArg g (read e g h t d))


end Wick

end Subthree.Frob
