import Subthree.WickEnumeration

/-! A symmetric two-slot input gives the same tensor for every enumeration of one pairing. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}

def Symmetric (v : Vec (Bool → J)) :=
  ∀ t : Bool → J, v (fun b => t (!b)) () = v t ()

lemma Symmetric.flip {v : Vec (Bool → J)} (h : Symmetric v) (s : Bool) (t : Bool → J) :
    v (fun b => t (xor b s)) () = v t () := by
  cases s
  · simp
  simpa using h t

lemma Symmetric.same [Fintype D] [Fintype B] {v : Vec (Bool → J)} (h : Symmetric v)
    (e : Bool × D ≃ A) (g : Bool × B ≃ A) (he : mate e = mate g) :
    blocks e (fun _ => v) = blocks g (fun _ => v) := by
  ext t
  rw [blocks_apply,blocks_apply,← (align e g he).prod_comp]
  apply prod_congr rfl
  intro d _
  simp_rw [aligned e g he]
  exact h.flip (turn e g d) (fun b => t (g (b,align e g he d)))

lemma symmetric_moment {V : Type} [Fintype V] (μ : Weights V) (x : V → Vec J) (f : V → ℝ) :
    Symmetric (moment μ (fun w => word (fun _ : Bool => x w)) f) := by
  intro t
  simp only [moment,meanVec,Matrix.sum_apply,Matrix.smul_apply,word_const,Fintype.prod_bool,
    Bool.not_true,Bool.not_false,mul_comm (x _ (t false) ()) (x _ (t true) ())]

lemma Symmetric.smul {v : Vec (Bool → J)} (h : Symmetric v) (c : ℝ) : Symmetric (c • v) := by
  intro t
  rw [Matrix.smul_apply,Matrix.smul_apply,h t]


end Wick

end Subthree.Frob
