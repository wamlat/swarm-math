import Subthree.CountSpan

/-! All terms in all approximations for both colours use one countable array of list pairs. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable [∀ i, DecidableEq (W i)] {J : ℕ → Type} [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (J i)] {Q : Partition W n}
variable (D : Series μ n)

abbrev Series.Index := Σ m : ℕ, Σ j : Bool, (D.batch m j).A

def Series.term (i : D.Index) := (D.batch i.1 i.2.1).term i.2.2

def Series.code : D.Index → ℕ := (Countable.exists_injective_nat D.Index).choose

lemma Series.code_inj : Function.Injective D.code :=
  (Countable.exists_injective_nat D.Index).choose_spec

def Series.source (hn : Tendsto n U atTop) : Input μ n :=
  Function.extend D.code (fun i => (D.term i).data) (fun _ => padding μ hn)

lemma Series.source_code (hn : Tendsto n U atTop) (i : D.Index) :
    D.source hn (D.code i) = (D.term i).data :=
  D.code_inj.extend_apply _ _ _

def Series.loc (m : ℕ) (j : Bool) (a : (D.batch m j).A) := D.code ⟨m,j,a⟩

def Series.depth (m : ℕ) (j : Bool) := univ.sup (D.loc m j)

lemma Series.loc_le (m : ℕ) (j : Bool) (a : (D.batch m j).A) :
    D.loc m j a ≤ D.depth m j := le_sup (mem_univ _)

def Series.value (m : ℕ) (j : Bool) (y : Space) :=
  ∑ a, (D.batch m j).c a * coord (D.loc m j a) y

lemma Series.value_meas (m : ℕ) (j : Bool) : Measurable (D.value m j) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.mul (coord_meas _)

end Subthree.Frob.Prefix
