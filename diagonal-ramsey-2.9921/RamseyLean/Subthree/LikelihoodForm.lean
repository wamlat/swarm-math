import Subthree.RunTracePairs

/-! Coefficient arrays formed by applying bounded operators to tensor products. Only the Gram kernel of the product matters. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Localize (prodVec productRows kron_product)
open scoped Classical
variable {L : Type} [Fintype L] {p q d e r₁ r₂ : ℕ} {a c : ℝ}
  {x : V → Vec I} {z : V → Vec J} {u : V → Vec K} {v : V → Vec L}

def Form (x : V → Vec I) (z : V → Vec J) (p q : ℕ) (b : ℝ) (u : V → Vec K) : Prop :=
  0 ≤ b ∧ ∃ (L : Type) (_ : Fintype L) (T : Matrix K L ℝ) (y : V → Vec L),
    Op T b ∧ (∀ i j, ⟪y i,y j⟫ = ⟪x i,x j⟫^p * ⟪z i,z j⟫^q) ∧ (∀ i, u i = T * y i)

omit [Fintype V] in
lemma Form.push (h : Form x z p q b u) {T : Matrix L K ℝ} (ht : Op T a) (ha : 0 ≤ a) :
    Form x z p q (a*b) (fun i => T * u i) := by
  obtain ⟨hb,E,_,M,y,hm,he,hu⟩ := h
  exact ⟨mul_nonneg ha hb,E,_,T*M,y,Op.trans ht ha hm,he,fun i => by simp only [hu,Matrix.mul_assoc]⟩

omit [Fintype V] in
lemma Form.weaken (h : Form x z p q b u) (hc : b ≤ c) :
    Form x z p q c u := by
  obtain ⟨hb,E,_,M,y,hm,he,hu⟩ := h
  exact ⟨hb.trans hc,E,_,M,y,fun _ => (hm _).trans (mul_le_mul_of_nonneg_right hc
    (norm_nonneg _)),he,hu⟩

end Subthree.Frob.Residual.Retain
