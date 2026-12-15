import Subthree.MeckeRegular

/-! The insertion vector has finite support and the same multiplicities on the subtype of occupied marks. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {J : Type} [Fintype J]
open Labels
variable {a : Fin k → Mark s} {h : r ≤ s}
open ProbabilityTheory Poisson
variable {G : Ω → Ξ}

variable {A : Type}

def levels (a : Fin k → A) := univ.image a

def slot (a : Fin k → A) (j : Fin k) : ↥(levels a) :=
  ⟨a j,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩

lemma order_out (a : Fin k → A) : ∀ b ∉ levels a, orderVector a b = 0 := by
  intro b hb
  let : IsEmpty (Occurs a b) :=
    ⟨fun j => hb (mem_image.mpr ⟨j.val,mem_univ _,j.property⟩)⟩
  exact Fintype.card_eq_zero

lemma order_card (a : Fin k → A) (b : A) [Fintype (Occurs a b)] :
    orderVector a b = Fintype.card (Occurs a b) :=
  @Fintype.card_congr _ _ (@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) _) _
    (Equiv.refl _)

lemma order_slot (a : Fin k → A) (b : ↥(levels a)) :
    orderVector (slot a) b = orderVector a b.val := by
  let e : Occurs (slot a) b ≃ Occurs a b.val :=
    Equiv.subtypeEquiv (Equiv.refl _) fun j => Subtype.ext_iff
  exact (order_card _ _).trans ((Fintype.card_congr e).trans (order_card _ _).symm)

lemma order_product (a : Fin k → A) (f : A → ℝ≥0∞) :
    ∏ b ∈ levels a, f b ^ orderVector a b = ∏ j, f (a j) := by
  rw [← prod_coe_sort,← (Equiv.sigmaFiberEquiv (slot a)).prod_comp (fun j => f (a j)),
    Fintype.prod_sigma]
  refine prod_congr rfl fun b _ => ?_
  have ht : orderVector a b.val = Fintype.card (Occurs (slot a) b) := by
    exact (order_slot a b).symm.trans (order_card _ _)
  rw [ht,← card_univ,← prod_const]
  exact prod_congr rfl fun j _ => congrArg f (congrArg Subtype.val j.property).symm

end Subthree.Frob.Prefix
