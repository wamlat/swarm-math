import Subthree.FlatFlags

/-! Summing the minimum event probabilities bounds the number of orthogonal exceptional directions. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Flat
open Labels
variable {u₁ : J → Vec I} {m k : ℕ} {q ε δ d B : ℝ}

def Large (μ : Weights W) (x : W → Vec I) (n ε : ℝ) (v : Vec I) : Prop :=
  ε ≤ n*μ.mean (hit x ε v)

lemma sum_mean (μ : Weights W) (f : W → J → ℝ) :
    ∑ j, μ.mean (fun i => f i j) = μ.mean (fun i => ∑ j, f i j) := by
  simp only [Weights.mean,mul_sum]
  exact sum_comm

lemma width (he : 0 < ε) (hu : Axial u₁) (hx : Prior μ x n d b a C)
    (hh : ∀ j, Large μ x n ε (u₁ j)) :
    (Fintype.card J:ℝ) ≤ (d/ε^2/ε)*n^2 := by
  have hs : ∑ _j : J, ε ≤ ∑ j, n*μ.mean (fun i => flags x ε u₁ i j) :=
    sum_le_sum fun j _ => hh j
  rw [← mul_sum,sum_mean,sum_const,card_univ,nsmul_eq_mul] at hs
  rw [div_mul_eq_mul_div,le_div_iff₀ he]
  exact (hs.trans (mul_le_mul_of_nonneg_left
    (μ.mean_le (length_bound he hu hx)) hx.power.le)).trans_eq (by ring)

omit [Fintype J] in
lemma flag_sums [DecidableEq J] (he : 0 < ε) (hu : Axial u₁)
    (hx : Projected μ x m q) (hB : exp 1/(q*ε^2) ≤ B) :
    smallSums μ (flags x ε u₁) m B := by
  intro S hs p hp
  have hq := hx.positive
  have hi (i : W) : ε^2*partialSum (flags x ε u₁) S i ≤ ∑ j ∈ S, ⟪u₁ j,x i⟫^2 := by
    rw [partialSum,mul_sum]
    exact sum_le_sum fun j _ => hit_sq he x (u₁ j) i
  have hn (i : W) : 0 ≤ partialSum (flags x ε u₁) S i :=
    sum_nonneg fun j _ => (hit_mem _ _ _ _).1
  have ht : μ.mean (fun i => exp (q*ε^2*partialSum (flags x ε u₁) S i)) ≤ exp 1 := by
    apply le_trans _ (subset_tail hx hu S (by exact_mod_cast hs))
    apply μ.mean_mono
    intro i
    rw [mul_assoc]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi i) hq.le)
  apply (exp_linear hn (by positivity : 0 < q*ε^2) ht hp).trans
  gcongr

end Flat

end Residual

end Subthree.Frob
