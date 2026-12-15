import Subthree.PrefixTupleTest

/-! For each fixed finite alphabet, all ordered candidates and code pairs together have at most polynomial size. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {q j l d : ℕ}
variable {k : ℕ} {h : q ≤ r} {A : Set (Fin k → Mark r)}

lemma pos_card (B : Input μ n) (q : ℕ) (hn : Tendsto n U atTop) :
    ∀ᶠ i in U, Fintype.card (Pos B q i) ≤ n i ^ 3 := by
  filter_upwards [(lists B q true).valid,hn.eventually (eventually_ge_atTop (lists B q true).k)]
    with i hi hu
  exact hi.size.trans ((Nat.mul_le_mul_right _ hu).trans_eq (by ring))

lemma tuples_card (B : Input μ n) (q k : ℕ) (hn : Tendsto n U atTop)
    (J : Type) [Fintype J] :
    ∀ᶠ i in U, Fintype.card ((Fin k → Pos B q i) × J × J) ≤ n i ^ (3*k+1) := by
  filter_upwards [pos_card B q hn,hn.eventually (eventually_ge_atTop (Fintype.card (J × J)))]
    with i hi hu
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_succ,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hi k) hu

end Subthree.Frob.Prefix
