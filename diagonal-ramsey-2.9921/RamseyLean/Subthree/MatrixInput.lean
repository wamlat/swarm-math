import Subthree.GramControl
import Subthree.RetainedLimit

/-! A finite input for the decomposition of a neighbourhood overlap.
All parameters other than the power and the scale will be fixed along a
run. A zero column matrix can use any active column's constants. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Ent
open scoped Topology
open Overlaps.Cert (Arm)
variable {s : Setting} {P : Plan s}

namespace Weighted
variable {W V : Type} [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {L : W → V → ℝ} {u δ c n r : ℝ}

def cost (u δ c : ℝ) := 2*Variation.opCost u δ c
def rowBudget (u δ : ℝ) := 2*(3*exp (2*C u δ))

lemma cost_pos (hu : 0 < u) (hc : 0 < c) (δ : ℝ) : 0 < cost u δ c := by
  unfold cost Variation.opCost
  positivity

structure Input (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (n r u δ c : ℝ) : Prop where
  power : 0 < n
  low : n ≤ r
  high : r ≤ n/c
  size : ∀ i y, |L i y| ≤ (2/c)*n
  budget : 0 < cost u δ c
  op : Op μ ν L (cost u δ c)
  tests : Restricted μ ν L u δ c

namespace Input
variable (h : Input μ ν L n r u δ c)
include h

lemma control :
    Control μ (gram ν L r) n (cost u δ c) (2/c) (rate u δ c) (rowBudget u δ) ∧
    Control ν (gram μ (flip L) r) n (cost u δ c) (2/c) (rate u δ c) (2*exp 1) := by
  have rf : Tests μ ν L (rate u δ c) (rowBudget u δ) := fun _ hg => h.tests.row_exp hg
  have rb : Tests ν μ (flip L) (rate u δ c) (2*exp 1) := fun _ hg => h.tests.col_exp hg
  exact both rf rb (div_pos (by norm_num) h.tests.param) h.power h.low h.size h.budget h.op

lemma rate_pos : 0 < rate u δ c / (2/c) :=
  div_pos h.tests.positive (div_pos (by norm_num) h.tests.param)

lemma product {σ : Weights W} {ρ : Weights V} (hs : AC σ μ) (hr : AC ρ ν) :
    σ.mean (fun i => ρ.mean (L i)) ≤ ((2+C u δ)/(c/2)) * (1+KL σ μ+KL ρ ν) :=
  h.tests.product hs hr

lemma zero {r' : ℝ} {ν' : Weights V} {L' : W → V → ℝ} (h0 : ∀ i y, L' i y = 0)
    (hr : n ≤ r') (hr' : r' ≤ n/c) : Input μ ν' L' n r' u δ c := by
  have hc := h.tests.param
  have hn := h.power
  have hh : L' = fun _ _ => 0 := funext (fun i => funext (h0 i))
  subst L'
  refine ⟨hn,hr,hr',?_,h.budget,?_,hc,h.tests.const,h.tests.cost,?_,?_,?_⟩
  · intro i y; rw [abs_zero]; positivity
  · intro f
    have he : energy μ (action ν' (fun _ _ => 0) f) = 0 := by
      simp [energy,action,Weights.mean_const]
    rw [he]
    exact mul_nonneg h.budget.le (energy_nn _ _)
  · intro i; exact ν'.mean_const _
  · intro ρ ha
    simp only [Weights.mean_const,mul_zero,zero_sub]
    have ht := h.tests.const
    have hv := Ent.nonneg ha
    exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold B; positivity))).trans (by norm_num)
  intro ρ ha
  simp only [Weights.mean_const,abs_zero]
  have ht := h.tests.cost
  have hv := Ent.nonneg ha
  positivity

end Input

end Weighted

namespace Matrix
variable {V : Type} [Fintype V] {p r c : ℝ} {n : ℕ} (A : Arm V p r)

lemma scale_lower (n : ℕ) : (n:ℝ) ≤ scale A n := by
  rw [scale,le_div_iff₀ A.bp]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold den
  linarith only [A.bp,A.hp]

lemma scale_upper (n : ℕ) (hc : 0 < c) (hb : c ≤ A.β) (hd : den A ≤ 1) :
    scale A n ≤ n/c :=
  (div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hd) A.bp.le).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hc hb)

lemma size_limit (hn : 100 ≤ n) (hc : 0 < c) (hb : c ≤ A.β)
    {i : V} (hi : 0 < A.Δ i) (hg : |A.ratio i-1| ≤ tolerance n) (y : V) :
    |L A n i y| ≤ (2/c)*n := by
  apply (bounded A n hi (hg.trans (Run.tolerance_le hn)) y).trans
  apply (div_le_div_of_nonneg_left (by positivity) hc hb).trans
  exact le_of_eq (by ring)

end Matrix
end Subthree
