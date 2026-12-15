module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Overlaps.Pointwise

/-! Finite probability weights and entrywise products of Gram matrices.
All powers in this file are entrywise, including the zeroth power. -/

@[expose] public section
noncomputable section
open Real Filter Topology Finset
namespace Overlaps

variable {ι : Type*}

/-- A real positive semidefinite kernel. -/
def Gram (X : ι → ι → ℝ) : Prop := (Matrix.of X).PosSemidef

variable {X Y : ι → ι → ℝ}

lemma Gram.add (hx : Gram X) (hy : Gram Y) : Gram (fun i j => X i j + Y i j) :=
  Matrix.PosSemidef.add hx hy

lemma Gram.mul (hx : Gram X) (hy : Gram Y) : Gram (fun i j => X i j * Y i j) :=
  Matrix.PosSemidef.hadamard hx hy

lemma Gram.scale (hx : Gram X) {c : ℝ} (hc : 0 ≤ c) :
    Gram (fun i j => c * X i j) :=
  Matrix.PosSemidef.smul hx hc

lemma Gram.zero : Gram (fun _ _ : ι => (0 : ℝ)) :=
  Matrix.PosSemidef.zero

variable [Fintype ι]

lemma Gram.one : Gram (fun _ _ : ι => (1 : ℝ)) := by
  have a := Matrix.posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℝ))
  unfold Gram
  convert a using 2
  ext i j
  simp [Matrix.vecMulVec]

lemma Gram.pow (hx : Gram X) (k : ℕ) : Gram (fun i j => (X i j)^k) := by
  induction k with
  | zero => simpa only [pow_zero] using (Gram.one (ι := ι))
  | succ k h =>
    simp only [pow_succ]
    exact h.mul hx

lemma Gram.affine (hx : Gram X) {c : ℝ} (hc : 0 ≤ c) :
    Gram (fun i j => 1 + c * X i j) := Gram.one.add (hx.scale hc)

lemma Gram.shift (hx : Gram X) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    Gram (fun i j => 1 + r * X i j / (n:ℝ)) := by
  simp only [div_eq_mul_inv, mul_right_comm r _ (n:ℝ)⁻¹]
  exact hx.affine (mul_nonneg hr (by positivity))

/-- In particular this applies to centred indicators with arbitrary nonnegative weights. -/
lemma gram_weighted {κ : Type*} [Fintype κ] (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (A : ι → κ → ℝ) : Gram (fun i j => ∑ k, w k * (A i k * A j k)) := by
  let M : Matrix ι κ ℝ := Matrix.of (fun i k => √(w k) * A i k)
  unfold Gram
  convert Matrix.posSemidef_self_mul_conjTranspose M using 2
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, M]
  apply sum_congr rfl
  intro k _
  rw [mul_mul_mul_comm (√(w k)) _ (√(w k)) _, Real.mul_self_sqrt (hw k)]

/-- Distribution on the common row set. -/
structure Weights (ι : Type*) [Fintype ι] where
  mass : ι → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace Weights
variable (μ : Weights ι)

/-- Expectation for two independent draws. -/
def avg (F : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, μ.mass i * μ.mass j * F i j

lemma avg_mono (H : ∀ i j, X i j ≤ Y i j) : μ.avg X ≤ μ.avg Y :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (H i j) (mul_nonneg (μ.nonneg i) (μ.nonneg j))

lemma avg_add (X Y : ι → ι → ℝ) :
    μ.avg (fun i j => X i j + Y i j) = μ.avg X + μ.avg Y := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_scale (r : ℝ) (X : ι → ι → ℝ) :
    μ.avg (fun i j => r * X i j) = r * μ.avg X := by
  simp only [avg, mul_sum, mul_left_comm r]

lemma avg_const (r : ℝ) : μ.avg (fun _ _ => r) = r := by
  simp only [avg, ← sum_mul, ← mul_sum, μ.total, mul_one, one_mul]

lemma avg_limit {F : ℕ → ι → ι → ℝ} (hf : ∀ i j, Tendsto (fun n => F n i j) atTop (𝓝 (X i j))) :
    Tendsto (fun n => μ.avg (F n)) atTop (𝓝 (μ.avg X)) :=
  tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
    (hf i j).const_mul (μ.mass i * μ.mass j)

end Weights

variable (μ : Weights ι)

lemma Gram.avg_nonneg (hx : Gram X) : 0 ≤ μ.avg X := by
  have h := Matrix.PosSemidef.dotProduct_mulVec_nonneg hx μ.mass
  simpa only [Weights.avg, Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.star_apply,
    star_trivial, mul_sum, mul_assoc, mul_comm, mul_left_comm] using h

theorem mixed_moment (hx : Gram X) (hy : Gram Y) (r k : ℕ) :
    0 ≤ μ.avg (fun i j => X i j ^ r * Y i j ^ k) :=
  ((hx.pow r).mul (hy.pow k)).avg_nonneg μ

/-- The nonlinear correction has nonnegative expectation. No exchange of
infinite sums is needed on a finite index set. -/
lemma exponential_moment (hx : Gram X) (hy : Gram Y) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ μ.avg (fun i j => X i j * Y i j * exp (r * (X i j + Y i j))) := by
  let F := fun (n : ℕ) (i j : ι) => X i j * Y i j * (1 + r*(X i j + Y i j)/(n:ℝ)) ^ n
  have hF : ∀ n, 0 ≤ μ.avg (F n) := fun n =>
    ((hx.mul hy).mul (((hx.add hy).shift hr n).pow n)).avg_nonneg μ
  exact ge_of_tendsto' (μ.avg_limit (F := F) fun i j =>
    (Real.tendsto_one_add_div_pow_exp (r*(X i j + Y i j))).const_mul (X i j * Y i j)) hF

open Param

/-- Two-overlap gain for any finite Gram pair, with no moment assumptions. -/
theorem gram_exponential_gain (hx : Gram X) (hy : Gram Y) :
    1 ≤ μ.avg (fun i j => min (exp (psi h + X i j + t*Y i j))
      (exp (psi (t*h) + t*X i j + Y i j))) := by
  refine le_trans ?_ (μ.avg_mono (fun i j => two_overlap_pointwise (X i j) (Y i j)))
  simp only [div_eq_inv_mul, mul_assoc]
  rw [Weights.avg_add, Weights.avg_const, Weights.avg_scale, Weights.avg_add,
      Weights.avg_add, Weights.avg_scale]
  have hp := exponential_moment μ hx hy s_pos.le
  simp only [mul_assoc] at hp
  exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr h_pos.le)
    (add_nonneg (add_nonneg (hx.avg_nonneg μ) (hy.avg_nonneg μ)) (mul_nonneg c_pos.le hp)))

end Overlaps
