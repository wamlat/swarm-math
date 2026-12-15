import Subthree.WickFlip

/-! Finite perfect pairings on an arbitrary slot type. There are no such pairings on an odd number of slots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}

abbrev Idx (A : Type) [Fintype A] := Fin (Fintype.card A / 2)

abbrev Matching (A : Type) [Fintype A] :=
  ↥(Set.range (mate (D := Idx A) (A := A)))

variable [Fintype A]

def enumeration (m : Matching A) : Bool × Idx A ≃ A := Classical.choose m.property

lemma enumeration_mate (m : Matching A) : mate (enumeration m) = m.val :=
  Classical.choose_spec m.property

lemma even (m : Matching A) : Fintype.card A = 2*Fintype.card (Idx A) := by
  simpa only [Fintype.card_prod,Fintype.card_bool] using
    (Fintype.card_congr (enumeration m)).symm

lemma empty_odd (ho : Odd (Fintype.card A)) : IsEmpty (Matching A) := by
  constructor
  intro m
  obtain ⟨k,hk⟩ := ho
  have := even m
  omega

lemma count [Fintype D] (e : Bool × D ≃ A) : Fintype.card D = Fintype.card (Idx A) := by
  have hn := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_bool] at hn
  rw [Fintype.card_fin]
  omega

def matching [Fintype D] (e : Bool × D ≃ A) : Matching A :=
  ⟨mate e,⟨relabel e (Fintype.equivOfCardEq (count e).symm) (fun _ => false),
    relabel_mate _ _ _⟩⟩

lemma matching_spec [Fintype D] (e : Bool × D ≃ A) :
    mate (enumeration (matching e)) = mate e := enumeration_mate _

lemma matching_enum (m : Matching A) : matching (enumeration m) = m :=
  Subtype.ext (enumeration_mate m)


end Wick

end Subthree.Frob
