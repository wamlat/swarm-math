import Subthree.LikelihoodForm

/-! Tensor products multiply the operator costs and add the two coefficient degrees. -/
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
lemma Form.tensor (h : Form x z p q b u) (g : Form x z r₁ r₂ c v) :
    Form x z (p+r₁) (q+r₂) (b*c) (productRows u v) := by
  obtain ⟨hb,E,_,M,y,hm,he,hu⟩ := h
  obtain ⟨hc,F,_,N,w,hn,hf,hv⟩ := g
  refine ⟨mul_nonneg hb hc,E × F,_,Quad.kron M N,productRows y w,
    Quad.kron_op hm hn hb hc,?_,?_⟩
  · intro i j
    change kernel (productRows y w) i j = _
    rw [Localize.product_kernel,kernel,kernel,he,hf,pow_add,pow_add]
    ring
  intro i
  rw [productRows,productRows,kron_product,hu,hv]

omit [Fintype V] in
lemma form_unit (x : V → Vec I) (z : V → Vec J)
    (he : ∀ i j, ⟪u i,u j⟫ = ⟪x i,x j⟫^p * ⟪z i,z j⟫^q) :
    Form x z p q 1 u := by
  refine ⟨zero_le_one,K,_,1,u,?_,he,fun i => (Matrix.one_mul _).symm⟩
  intro _ _ D
  rw [Matrix.one_mul,one_mul]

omit [Fintype V] in
lemma form_linear (x : V → Vec I) (z : V → Vec J) : Form x z 1 0 1 x :=
  form_unit x z fun _ _ => by simp

omit [Fintype V] in
lemma form_matrix (x : V → Vec I) (z : V → Vec J) : Form x z 0 1 1 z :=
  form_unit x z fun _ _ => by simp

end Subthree.Frob.Residual.Retain
