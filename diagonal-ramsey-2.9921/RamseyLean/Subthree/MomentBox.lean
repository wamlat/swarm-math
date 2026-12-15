import Subthree.Charge

/-! Work in the compact closure of the attainable coordinate
moments. In this formulation there is no need to prove a bound
on a maximizing sequence of coefficients. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Set
namespace Box

def realized (n : ℕ) (d : ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ h : ∀ i, 0 ≤ y i, Nonempty (Selection ⟨n,0,y,le_rfl,h⟩ d)}

def feasible (n : ℕ) (d : ℝ) := closure (realized n d)

variable {n : ℕ} {d t : ℝ} {y : Fin n → ℝ}

def value (t : ℝ) (y : Fin n → ℝ) := (∑ i, f (t*y i))/2

lemma box (n : ℕ) (hd : 0 < d) : feasible n d ⊆ Icc 0 1 := by
  apply closure_minimal _ isClosed_Icc
  rintro y ⟨hy,⟨s⟩⟩
  exact ⟨hy,fun i => s.unit hd i⟩

lemma compact (n : ℕ) (hd : 0 < d) : IsCompact (feasible n d) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (box n hd)

lemma continuous (n : ℕ) (hd : 0 < d) (ht : t ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (value (n := n) t) (feasible n d) := by
  have hp (i : Fin n) : ContinuousOn (fun y : Fin n → ℝ => f (t*y i)) (feasible n d) := by
    have h : Continuous (fun y : Fin n → ℝ => t*y i) := by fun_prop
    exact h.neg.continuousOn.sub ((continuous_const.sub h).continuousOn.log (by
      intro y hy
      have h1 : y i ≤ 1 := (box n hd hy).2 i
      exact (sub_pos.mpr ((mul_le_of_le_one_right ht.1.le h1).trans_lt ht.2)).ne'))
  exact (continuousOn_finsetSum _ (fun i _ => hp i)).div_const _

def Maximum (d t : ℝ) (y : Fin n → ℝ) :=
  y ∈ feasible n d ∧ IsMaxOn (value t) (feasible n d) y

theorem attain (hd : 0 < d) (ht : t ∈ Ioo (0:ℝ) 1) (hy : y ∈ realized n d) :
    ∃ z : Fin n → ℝ, Maximum d t z ∧ value t y ≤ value t z := by
  have he : y ∈ feasible n d := subset_closure hy
  obtain ⟨z,hz,hm⟩ := (compact n hd).exists_isMaxOn ⟨y,he⟩ (continuous n hd ht)
  exact ⟨z,⟨hz,hm⟩,hm he⟩

end Box
end Subthree.Regular
