import Subthree.MeckeOrders

/-! Counting injective choices in a prefix box gives precisely the falling factorial density. -/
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

def Paths.array (D : Paths Ω) (s : ℕ) := state (Prefix.counts D.data s)

lemma Paths.Law.array_meas (hp : D.Law P) (s : ℕ) : Measurable (D.array s) :=
  (hp.factorials s).state_meas

theorem Paths.matching_density (D : Paths Ω) (ha : ∀ j, inside h (a j)) (ω : Ω) :
    ((D.matching r a ω).card:ℝ≥0∞) = density (levels a) (orderVector a) (D.array s ω) := by
  rw [D.matching_eq ha]
  have e : a = Subtype.val ∘ slot a := rfl
  conv_lhs => rw [e,Snapshot.ways_count _ Subtype.val_injective,Nat.cast_prod]
  conv_rhs => rw [density,← prod_coe_sort]
  apply prod_congr rfl
  intro b _
  rw [← order_slot]
  rfl

lemma Paths.Law.factor_cylinders (hp : D.Law P) (ha : ∀ j, inside h (a j)) :
    factor P (Prefix.counts D.data s) (levels a) (orderVector a) =
      ∏ j, (D.intensity P).restrict (visible r) (cylinder (a j)) := by
  unfold factor
  rw [order_product]
  refine prod_congr rfl fun j _ => ?_
  rw [D.restrict_cylinder P (ha j),count_integral ((hp.factorials s).first (a j))]
  rfl

end Subthree.Frob.Prefix
