import Subthree.LikelihoodReferenceScale

/-! Split the normal input into the quadratic coordinates and the linear coordinates. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}
open Localize (whitening retained white_covariance whitening_op Isotropic multiplier)
variable [DecidableEq W] [DecidableEq I] [DecidableEq J]
variable {m k l : ℕ} {D : Split μ A}
namespace Coordinates
variable (U : Coordinates D y z m δ)
variable {d p q : ℕ}
  {x : V → Vec J} {T : V → Vec (I × I)} {Y : V → Vec (Fin d → I ⊕ J)}
open FactorTerm
open MeasureTheory Regular

lemma reference_split (a : A) (w : I ⊕ J → ℝ) :
    U.referenceSample a w =
      pairVec (((√(√(m:ℝ)))⁻¹ • U.p a) * Tensor.vec (fun i => w (.inl i)))
        (((√(m:ℝ))⁻¹ • U.q a) * Tensor.vec (fun j => w (.inr j))) := by
  have he : Tensor.vec w = pairVec (Tensor.vec fun i => w (.inl i))
      (Tensor.vec fun j => w (.inr j)) := by
    ext i
    cases i <;> rfl
  rw [referenceSample,referenceRoot,he,diagonal_vec]

omit [Fintype V] in
lemma reference_linear (a : A) (v : V) (hx : U.q a * x v = x v)
    (S : V → Matrix I I ℝ) (w : I ⊕ J → ℝ) :
    FactorTerm.measure m x S v (U.referenceSample a w) 0 =
      ⟪Tensor.vec (fun j => w (.inr j)),x v⟫ := by
  rw [FactorTerm.measure,FactorTerm.value,reference_split,read_right]
  exact scale_linear (U.q_proj a) U.size hx _

omit [Fintype V] in
lemma reference_quadratic (a : A) (v : V)
    (S : V → Matrix I I ℝ) (hs : (S v)ᵀ = S v) (hp : U.p a * S v = S v)
    (x : V → Vec J) (w : I ⊕ J → ℝ) (d : ℕ) :
    FactorTerm.measure m x S v (U.referenceSample a w) (d+1) =
      ⟪Tensor.vec (fun i => w (.inl i)),(S v)^(d+1)*Tensor.vec (fun i => w (.inl i))⟫ -
        ((S v)^(d+1)).trace := by
  rw [FactorTerm.measure,FactorTerm.value,FactorTerm.value,reference_split,read_left,
    scale_power (U.p_proj a) (Real.sqrt_pos.mpr U.size) hs hp]


end Coordinates

end Subthree.Frob.Residual.Retain
