import Subthree.RunFlatSpace

/-! The same complement works for positive and negative coordinate tails at every larger threshold. -/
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

variable [DecidableEq I] {P Q : Matrix I I ℝ}

def exceed (x : W → Vec I) (τ : ℝ) (v : Vec I) (i : W) : ℝ :=
  if τ ≤ |⟪v,x i⟫| then 1 else 0

omit [Fintype W] [DecidableEq I] in
lemma both_sides {τ : ℝ} (ht : ε ≤ τ) (x : W → Vec I) (v : Vec I) (i : W) :
    exceed x τ v i ≤ hit x ε v i + hit x ε (-v) i := by
  have hh := (hit_mem x ε v i).1
  have hk := (hit_mem x ε (-v) i).1
  unfold exceed
  split
  · next h =>
      rcases le_abs.mp (ht.trans h) with h|h
      · rw [hit,ite_eq_left h]
        exact le_add_of_nonneg_right hk
      have he : ε ≤ ⟪-v,x i⟫ := by rw [inner_neg_left]; linarith
      rw [show hit x ε (-v) i = 1 by rw [hit,ite_eq_left he]]
      exact le_add_of_nonneg_left hh
  exact add_nonneg hh hk

lemma Good.absolute (h : Good μ x n ε δ P) (hn : 0 ≤ n) {τ : ℝ} (ht : ε ≤ τ)
    {v : Vec I} (hv : ‖v‖ = 1) (hf : P*v = v) :
    n*μ.mean (exceed x τ v) < 2*ε := by
  have ha := h.bound v hv hf
  have hb := h.bound (-v) (by rw [norm_neg,hv]) (by rw [Matrix.mul_neg,hf])
  apply (mul_le_mul_of_nonneg_left (μ.mean_mono (both_sides ht x v)) hn).trans_lt
  rw [Weights.mean_add,mul_add,two_mul]
  exact add_lt_add ha hb

end Flat

end Residual

end Subthree.Frob
