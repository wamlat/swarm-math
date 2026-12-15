import Subthree.LikelihoodTest

/-! Relabel tensor coordinates without changing the contraction bound. -/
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

omit [Fintype V] in
lemma Form.pull (h : Form x z p q b u) (f : L ≃ K) :
    Form x z p q b (fun i => Tensor.pull f (u i)) := by
  obtain ⟨hb,E,_,M,y,hm,he,hu⟩ := h
  refine ⟨hb,E,_,Slots.relabel M f.symm (Equiv.refl _),y,
    Slots.relabel_op hm hb _ _,he,?_⟩
  intro i
  simp only [hu]
  ext j t
  cases t
  have h := Slots.relabel_entry M f.symm (Equiv.refl _) (y i) (f j)
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

omit [Fintype V] in
lemma Form.box (h : Form x z p q b u) (g : Form x z r₁ r₂ c v) (f : K × L ≃ A) :
    Form x z (p+r₁) (q+r₂) (b*c) (fun i => Tensor.box f (u i) (v i)) :=
  (h.tensor g).pull f.symm

omit [Fintype V] in
lemma Form.smul (h : Form x z p q b u) (r : ℝ) :
    Form x z p q (|r| * b) (fun i => r • u i) := by
  obtain ⟨hb,E,_,M,y,hm,he,hu⟩ := h
  exact ⟨by positivity,E,_,r • M,y,Op.smul hm r,he,
    fun i => by simp only [hu,Matrix.smul_mul]⟩

end Subthree.Frob.Residual.Retain
