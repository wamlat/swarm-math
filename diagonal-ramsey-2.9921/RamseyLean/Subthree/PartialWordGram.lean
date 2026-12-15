import Subthree.SeedProducts

/-! Inner products factor over precisely the active slots. The empty product has unit Gram kernel. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

open Tensor Coupling Overlaps Observe Residual

variable {A W I J K : Type} [Fintype A] [DecidableEq A] [Fintype W] [Fintype I]
  [Nonempty I] [Fintype J] [Fintype K] {μ : Weights W} {t u v : W → Table A I}
  {Z : Matrix J (A → I) ℝ} {B C D S : Finset A} {R T : Finset (Finset A)}
  {a b c d H N L₀ : ℝ} {G F : ℕ → ℝ} {r : ℕ}

variable {X : A → W → Vec I} {i j : A}

omit [Fintype A] [Nonempty I] [Fintype W] in
lemma partial_inner (X : A → W → Vec I) (S : Finset A) (v w : W) :
    ⟪partialWord X S v,partialWord X S w⟫ = ∏ i ∈ S, ⟪X i v,X i w⟫ := by
  rw [partialWord,partialWord,word_inner]
  exact Finset.prod_attach S (fun i => ⟪X i v,X i w⟫)

omit [Fintype A] [Nonempty I] in
lemma partial_energy (μ : Weights W) (X : A → W → Vec I) (i : A) :
    energy μ (partialWord X {i}) = energy μ (X i) := by
  unfold energy
  apply congrArg μ.mean
  funext w
  rw [← real_inner_self_eq_norm_sq,partial_inner,prod_singleton,real_inner_self_eq_norm_sq]

omit [Fintype A] [Nonempty I] in
lemma partial_step (μ : Weights W) (X : A → W → Vec I) (hi : i ∉ S) (p : ℕ) :
    gramMoment μ (partialWord X (insert i S)) p ≤ gramMoment μ (X i) (2*p) +
      gramMoment μ (partialWord X S) (2*p) := by
  rw [gramMoment,gramMoment,gramMoment,← Weights.avg_add]
  apply μ.avg_mono
  intro v w
  rw [kernel,partial_inner,prod_insert hi,kernel,kernel,partial_inner,
    mul_pow,Nat.mul_comm 2 p,pow_mul,pow_mul]
  generalize ⟪X i v,X i w⟫ ^ p = x
  generalize (∏ j ∈ S, ⟪X j v,X j w⟫) ^ p = y
  nlinarith only [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]

end Slots

end Subthree.Frob
