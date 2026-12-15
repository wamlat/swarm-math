import Subthree.RunWeightedPolynomial

/-! Vector-valued homogeneous row polynomials represented by bounded maps on ordinary tensor powers. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open scoped Classical
variable {d e p q : ℕ} {L S T : Type} [Fintype L] [Fintype S] [Fintype T]
  {f : Vec K → Vec I} {g : Vec K → Vec J} {ds : S → ℕ} {es : T → ℕ}
  {a c : ℝ}

def Component (d : ℕ) (b : ℝ) (f : Vec K → Vec I) : Prop :=
  0 ≤ b ∧ ∃ D : Matrix I (Fin d → K) ℝ, Op D b ∧ ∀ w, f w = D * pureWord d w

def Expansion (ds : S → ℕ) (b : ℝ) (f : Vec K → Vec I) : Prop :=
  ∃ h : S → Vec K → Vec I, (∀ s, Component (ds s) b (h s)) ∧ ∀ w, f w = ∑ s, h s w

lemma Component.weaken (h : Component d b f) (hle : b ≤ a) : Component d a f := by
  obtain ⟨hb,D,hd,hD⟩ := h
  exact ⟨hb.trans hle,D,fun _ => (hd _).trans (mul_le_mul_of_nonneg_right hle
    (norm_nonneg _)),hD⟩

lemma Component.post (h : Component d b f) (hc : 0 ≤ c) {U : Matrix J I ℝ}
    (hu : Op U c) : Component d (c*b) (fun w => U * f w) := by
  obtain ⟨hb,D,hd,hD⟩ := h
  exact ⟨mul_nonneg hc hb,U*D,Op.trans hu hc hd,fun w => by simp only [hD,Matrix.mul_assoc]⟩

lemma Component.smul (h : Component d b f) (r : ℝ) :
    Component d (|r| * b) (fun w => r • f w) := by
  obtain ⟨hb,D,hd,hD⟩ := h
  exact ⟨mul_nonneg (abs_nonneg _) hb,r • D,Op.smul hd r,
    fun w => by simp only [hD,Matrix.smul_mul]⟩

end Subthree.Frob.Residual.Retain
