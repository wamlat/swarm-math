import Subthree.HeavyPrediction

/-! Convert each column into a probability density by adding a nonnegative constant. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}

structure Column (ν : Weights V) where
  h : V → ℝ
  nn : ∀ y, 0 ≤ h y
  unit : ν.mean h = 1

def Column.law (c : Column ν) : Weights V where
  mass y := ν.mass y * c.h y
  nonneg y := mul_nonneg (ν.nonneg y) (c.nn y)
  total := c.unit

lemma Column.integrate (c : Column ν) (f : V → ℝ) :
    c.law.mean f = ν.mean (fun y => c.h y * f y) := by
  simp only [Weights.mean,law,mul_assoc]

def shift (ν : Weights V) (v : V → L → ℝ) (n : ℕ) (D : ℝ) (l : L) :=
  1 - n/D * ν.mean (fun y => v y l)

lemma shift_range (hv : Family ν v n m D) (l : L) :
    0 ≤ shift ν v n D l ∧ shift ν v n D l ≤ 1 := by
  have hd := hv.constant
  have hn := hv.power
  have h := mul_le_mul_of_nonneg_left (hv.rare l) (by positivity : 0 ≤ n / D)
  have hp := ν.mean_nonneg fun y => hv.nonneg y l
  unfold shift
  exact ⟨sub_nonneg.mpr (h.trans_eq (by field_simp)),sub_le_self _ (by positivity)⟩

def columns (hv : Family ν v n m D) (l : L) : Column ν where
  h y := shift ν v n D l + n/D * v y l
  nn y := add_nonneg (shift_range hv _).1
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hv.constant.le) (hv.nonneg _ _))
  unit := by rw [Weights.mean_add,Weights.mean_const,Weights.mean_scale,shift,sub_add_cancel]

end Subthree.Labels.Samples
