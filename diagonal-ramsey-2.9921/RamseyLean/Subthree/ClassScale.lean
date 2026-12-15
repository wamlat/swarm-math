import Subthree.ClassCharges

/-! A common scale for all columns in a class. This avoids any
pointwise bound on their lengths. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b c : ℝ}
  {a v : I → ℝ} {m : ℕ}
variable {A : W → I → ℝ} {D : V → I → ℝ}

def band (v : I → ℝ) := ⌊lengthSq v⌋₊
def radius (k : ℕ) := √((k:ℝ)+1)
def unitColumn (v : I → ℝ) (l : I) := v l / radius (band v)
def testRow (θ : ℝ) (k : ℕ) (a : I → ℝ) (l : I) := θ * radius k * a l

lemma radius_pos (k : ℕ) : 0 < radius k := by unfold radius; positivity

lemma radius_sq (k : ℕ) : radius k ^ 2 = (k:ℝ)+1 := Real.sq_sqrt (by positivity)

lemma band_le (v : I → ℝ) : (band v:ℝ) ≤ lengthSq v := Nat.floor_le (length_nn _)

lemma unit_le (v : I → ℝ) : lengthSq (unitColumn v) ≤ 1 := by
  simp only [lengthSq,unitColumn,div_pow,← sum_div,radius_sq]
  rw [div_le_iff₀ (by positivity),one_mul]
  exact (Nat.lt_floor_add_one (lengthSq v)).le

lemma length_test (θ : ℝ) (k : ℕ) (a : I → ℝ) :
    lengthSq (testRow θ k a) = θ^2*((k:ℝ)+1)*lengthSq a := by
  simp only [lengthSq,testRow,mul_pow,radius_sq,mul_sum]

lemma pair_scale (θ : ℝ) (a v : I → ℝ) :
    (∑ l, testRow θ (band v) a l * unitColumn v l) = θ * ∑ l, a l*v l := by
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  have := radius_pos (band v)
  unfold testRow unitColumn
  field_simp

lemma test_cost (σ : Weights W) (A : W → I → ℝ) (θ : ℝ) (k : ℕ) :
    6 + 2*KL σ μ + 2*σ.mean (fun i => lengthSq (testRow θ k (A i))) + 2*k =
      6 + 2*KL σ μ + 2*θ^2*σ.mean (fun i => lengthSq (A i))*((k:ℝ)+1) + 2*k := by
  simp only [length_test,Weights.mean_scale]
  ring

end Subthree.Signs
