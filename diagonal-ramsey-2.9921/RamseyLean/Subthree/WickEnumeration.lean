import Subthree.WickMatching

/-! An ordered list of oriented pairs is equivalent to a perfect pairing, a permutation of the pair labels, and one flip per pair. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}

variable [Fintype A]

def layout (A : Type) [Fintype A] :
    (Bool × Idx A ≃ A) ≃ Matching A × Equiv.Perm (Idx A) × (Idx A → Bool) where
  toFun e := (matching e,align e (enumeration (matching e)) (matching_spec e).symm,
    turn e (enumeration (matching e)))
  invFun p := relabel (enumeration p.1) p.2.1 p.2.2
  left_inv e := relabel_surj _ e (matching_spec e).symm
  right_inv := by
    rintro ⟨m,q,v⟩
    let e := relabel (enumeration m) q v
    have he : matching e = m := Subtype.ext
      ((relabel_mate (enumeration m) q v).trans (enumeration_mate m))
    apply Prod.ext he
    apply Prod.ext
    · apply Equiv.ext
      intro d
      change idx e (enumeration (matching e)) d = q d
      rw [he]
      exact congrFun (relabel_idx _ _ _) d
    change turn e (enumeration (matching e)) = v
    rw [he]
    exact relabel_turn _ _ _

lemma even_layout {k : ℕ} (h : Fintype.card A = 2*k) :
    Nonempty (Bool × Idx A ≃ A) := by
  apply Fintype.card_eq.mp
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,h]
  omega

theorem card [DecidableEq A] {k : ℕ} (h : Fintype.card A = 2*k) :
    Fintype.card (Matching A) * (k.factorial * 2^k) = (2*k).factorial := by
  obtain ⟨e⟩ := even_layout h
  have he := (Fintype.card_congr (layout A)).symm.trans (Fintype.card_equiv e)
  have he' := he.trans (congrArg Nat.factorial ((Fintype.card_congr e).trans h))
  have hk : Fintype.card (Idx A) = k := by rw [Fintype.card_fin,h]; omega
  simpa only [Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,Fintype.card_bool,hk] using he'


end Wick

end Subthree.Frob
