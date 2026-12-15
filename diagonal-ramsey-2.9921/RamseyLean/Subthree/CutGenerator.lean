import Subthree.FourthCut

/-! A generator represents the original rectangular operator divided
by the square root of the power. Its products are already in the
normalization of the limiting row space. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

structure Generator (I J : ℕ → Type) [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (n : ℕ → ℕ) where
  T : ∀ i, Mats I J i
  C : ℝ
  nn : 0 ≤ C
  second : ∀ᶠ i in U, ‖T i‖ ≤ C * √(n i:ℝ)
  fourth : ∀ᶠ i in U, ‖gram T i‖ ≤ C

namespace Generator

variable (A : Generator I J n)

lemma controlled : Controlled (gram A.T) := Controlled.of_bound A.fourth

def level (m : ℕ) := (m:ℝ)+1

lemma level_pos (m : ℕ) : 0 < level m := by unfold level; positivity

theorem cut_exists (m : ℕ) (i : ℕ) :
    ∃ D : Mats J J i, Op D 1 ∧ Op (A.T i * D) (level m / √(n i:ℝ)) ∧
      level m / √(n i:ℝ) * ‖A.T i * D - A.T i‖ ≤ ‖gram A.T i‖ := by
  have hp := level_pos m
  obtain ⟨D,hd,ho,he⟩ := fourth_cut (A.T i) (sq_nonneg (level m / √(n i:ℝ)))
  rw [Real.sqrt_sq (by positivity)] at ho
  refine ⟨D,hd,ho,le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  rw [mul_pow]
  exact he

def cut (m i : ℕ) : Mats J J i := (A.cut_exists m i).choose

lemma cut_bound (m i : ℕ) : Op (A.cut m i) 1 := (A.cut_exists m i).choose_spec.1

def trunc (m : ℕ) : Generator I J n where
  T i := A.T i * A.cut m i
  C := A.C
  nn := A.nn
  second := by
    filter_upwards [A.second] with i hi
    exact (Op.right (A.cut_bound m i) zero_le_one _).trans ((one_mul _).trans_le hi)
  fourth := by
    filter_upwards [A.fourth] with i hi
    exact (gram_contraction _ (A.cut_bound m i)).trans hi

lemma truncated (m i : ℕ) : Op ((A.trunc m).T i) (level m / √(n i:ℝ)) :=
  (A.cut_exists m i).choose_spec.2.1

lemma tail (hn : Tendsto n U atTop) (m : ℕ) :
    ∀ᶠ i in U, ‖(A.trunc m).T i - A.T i‖ ≤ allowance m * (A.C * √(n i:ℝ)) := by
  filter_upwards [A.fourth,hn.eventually (eventually_gt_atTop (0:ℕ))] with i hi hh
  have hp := level_pos m
  have he := (A.cut_exists m i).choose_spec.2.2.trans hi
  have hs : 0 < √(n i:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (div_pos hp hs)
  exact he.trans_eq (by rw [show allowance m = 1/level m from rfl]; field_simp)

end Generator
end Subthree.Frob
