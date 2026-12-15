import Subthree.ChaosTensor

/-! Finite expansions are stable under coordinate changes and tensor products. -/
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

lemma Component.identity (K : Type) [Fintype K] : Component 1 1 (fun w : Vec K => w) := by
  let E := Equiv.funUnique (Fin 1) K
  have h : Op (1 : Matrix K K ℝ) 1 := by
    intro _ _ M
    rw [Matrix.one_mul,one_mul]
  refine ⟨zero_le_one,_,Slots.relabel_op h zero_le_one (Equiv.refl K) E.symm,?_⟩
  intro w
  ext i u
  cases u
  have he := Slots.relabel_entry (1 : Matrix K K ℝ) (Equiv.refl K) E.symm (pureWord 1 w) i
  rw [Matrix.one_mul,pure_one] at he
  rw [pure_one]
  simpa [E,pull,Tensor.vec] using he.symm

lemma Expansion.box (h : Expansion ds b f) (k : Expansion es c g)
    (u : I × J ≃ L) :
    Expansion (fun r : S × T => ds r.1 + es r.2) (b*c)
      (fun w => Tensor.box u (f w) (g w)) := by
  obtain ⟨x,hx,hf⟩ := h
  obtain ⟨y,hy,hg⟩ := k
  refine ⟨fun r w => Tensor.box u (x r.1 w) (y r.2 w),fun r => (hx _).box (hy _) u,?_⟩
  intro w
  ext i
  simp only [hf,hg,Tensor.box,Tensor.vec,Matrix.of_apply,Matrix.sum_apply,Fintype.sum_prod_type,
    sum_mul,mul_sum]
  rw [sum_comm]

lemma Expansion.post (h : Expansion ds b f) (hc : 0 ≤ c) {U : Matrix J I ℝ}
    (hu : Op U c) : Expansion ds (c*b) (fun w => U * f w) := by
  obtain ⟨x,hx,hf⟩ := h
  exact ⟨fun s w => U * x s w,fun s => (hx s).post hc hu,fun w => by
    simp only [hf,Matrix.mul_sum]⟩

end Subthree.Frob.Residual.Retain
