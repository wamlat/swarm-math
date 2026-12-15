import Subthree.PivotHistoryCost

/-! Comparing the retained rows charged at the original objective with all rows at the new objective. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Frob.Residual Frob.Residual.Pivot
open Overlaps.Cert (Arm Seed Feature factor allowed)
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {V : Type} [Fintype V] [DecidableEq V] {s : Setting} {P : Plan s}
  {Y Z Y' Z' : Finset V} {r t : ℕ} {a b : Seed V} {C : Colour V} {K : Scale P}

lemma State.retained_sum (x : State P) (f : Subtype x.retained → ℝ) (g : x.V → ℝ)
    (hn : ∀ i, 0 ≤ g i)
    (h : ∀ i : Subtype x.retained, x.K.entry x.C x.Y x.Z x.a x.b i.val * f i ≤ g i.val) :
    x.witness.top.μ.kept x.retained * x.law.mean f * x.K.total x.C x.Y x.Z x.a x.b ≤
      ∑ i, g i := by
  rw [Weights.mean,mul_sum,Finset.sum_mul]
  refine le_trans (b := ∑ i : Subtype x.retained, g i.val) ?_ ?_
  · apply sum_le_sum
    intro i _
    have hk := (by norm_num : (0:ℝ) < 1/2).trans_le x.half
    rw [← mul_assoc,State.law,Weights.restrict,mul_div_cancel₀ _ hk.ne',
      mul_right_comm,x.witness.top.mass]
    exact h i
  rw [← sum_subtype (univ.filter x.retained)
    (by simp : ∀ i, i ∈ univ.filter x.retained ↔ x.retained i) g]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hn i

lemma State.in_domains (x : State P) (w : Subtype x.retained) :
    w.val ∈ x.Y ∧ w.val ∈ x.Z := (x.witness.top.live w.property.1).1

def survival (Y Z : Finset V) (i : V) : ℝ := if i ∈ Y ∧ i ∈ Z then 1 else 0

omit [Fintype V] in
lemma survival_mem (Y Z : Finset V) (i : V) :
    0 ≤ survival Y Z i ∧ survival Y Z i ≤ 1 := by
  unfold survival
  split <;> simp

lemma survival_self (x : State P) (w : Subtype x.retained) :
    survival x.Y x.Z w.val = 1 := by simp [survival,x.in_domains w]

end Subthree
