import Subthree.ChaosComponent

/-! Tensoring homogeneous maps adds the degrees and multiplies the costs. -/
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

lemma Component.box (h : Component d b f) (k : Component e c g)
    (u : I × J ≃ L) : Component (d+e) (b*c) (fun w => Tensor.box u (f w) (g w)) := by
  obtain ⟨hb,M,hm,hM⟩ := h
  obtain ⟨hc,N,hn,hN⟩ := k
  let v := glue (finSumFinEquiv (m := d) (n := e)) K
  refine ⟨mul_nonneg hb hc,_,Slots.relabel_op (Quad.kron_op hm hn hb hc) (mul_nonneg hb hc) u v,?_⟩
  intro w
  have he : pull v (pureWord (d+e) w) = Localize.prodVec (pureWord d w) (pureWord e w) := by
    unfold pureWord
    rw [word_split (finSumFinEquiv (m := d) (n := e))]
    ext ⟨i,j⟩
    simp [pull,v,Tensor.box,Tensor.vec,Localize.prodVec]
  ext l t
  cases t
  obtain ⟨⟨i,j⟩,rfl⟩ := u.surjective l
  rw [Slots.relabel_entry,he,Localize.kron_product]
  simp only [Tensor.box,Tensor.vec,Matrix.of_apply,Equiv.symm_apply_apply,hM,hN,
    Localize.prodVec,Equiv.refl_symm,Equiv.refl_apply]

lemma Component.constant (K : Type) [Fintype K] (x : Vec I) :
    Component 0 ‖x‖ (fun _ : Vec K => x) := by
  let M : Matrix I (Fin 0 → K) ℝ := Matrix.of fun i _ => x i ()
  have he : ‖M‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_square,squares]
    simp [M]
  refine ⟨norm_nonneg _,M,fun y => (op_of_frob M y).trans_eq (by rw [he]),?_⟩
  intro w
  ext i
  simp [M,Matrix.mul_apply,pureWord,word,Tensor.vec]

end Subthree.Frob.Residual.Retain
