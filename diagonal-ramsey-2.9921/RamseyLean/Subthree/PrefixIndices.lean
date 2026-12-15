import Subthree.PrefixInputs

/-! Within every prefix order positions first by input index and then by a fixed enumeration of that input. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}

def offset (B : Input μ n) (i j : ℕ) := ∑ a ∈ range j, Fintype.card ((B a).L i)

def index (t : Pos B r i) :=
  offset B i t.1.val + (Fintype.equivFin ((B t.1.val).L i) t.2).val

lemma index_lt {a b : Pos B r i} (h : a.1.val < b.1.val) : index a < index b := by
  have he : offset B i (a.1.val+1) ≤ offset B i b.1.val :=
    sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => Nat.zero_le _
  have ha := (Fintype.equivFin ((B a.1.val).L i) a.2).isLt
  unfold offset at he
  rw [sum_range_succ] at he
  exact (Nat.add_lt_add_left ha _).trans_le (he.trans (Nat.le_add_right _ _))

lemma index_inj (B : Input μ n) (r i : ℕ) :
    Function.Injective (index (B := B) (r := r) (i := i)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have he : a = b := by
    apply Fin.ext
    exact le_antisymm (le_of_not_gt fun ht => (index_lt (a := ⟨b,y⟩) (b := ⟨a,x⟩) ht).ne h.symm)
      (le_of_not_gt fun ht => (index_lt (a := ⟨a,x⟩) (b := ⟨b,y⟩) ht).ne h)
  subst b
  exact congrArg (Sigma.mk a) ((Fintype.equivFin _).injective
    (Fin.ext (Nat.add_left_cancel h)))

def order (B : Input μ n) (r i : ℕ) : Pos B r i ↪ ℕ := ⟨index,index_inj B r i⟩

end Subthree.Frob.Prefix
