import Subthree.DeviationEnvelope

/-! Products on disjoint slots and differences of row families have dimension-independent envelopes. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

def productEnvelope (G H : ℕ → ℝ) (p : ℕ) := G (2*p) + H (2*p)

lemma box_moment (μ : Weights W) (x : W → Vec I) (y : W → Vec J)
    (e : I × J ≃ K) (p : ℕ) :
    gramMoment μ (fun i => Tensor.box e (x i) (y i)) p ≤
      gramMoment μ x (2*p) + gramMoment μ y (2*p) := by
  rw [gramMoment,gramMoment,gramMoment,← Weights.avg_add]
  apply μ.avg_mono
  intro i j
  simp only [kernel,box_inner,mul_pow,Nat.mul_comm 2 p,pow_mul]
  nlinarith only [sq_nonneg (⟪x i,x j⟫^p - ⟪y i,y j⟫^p),
    sq_nonneg (⟪x i,x j⟫^p),sq_nonneg (⟪y i,y j⟫^p)]

lemma Envelope.box {y : W → Vec J} (hx : Envelope μ x G) (hy : Envelope μ y H)
    (e : I × J ≃ K) :
    Envelope μ (fun i => Tensor.box e (x i) (y i)) (productEnvelope G H) :=
  fun p => (box_moment μ x y e p).trans (add_le_add (hx _) (hy _))

lemma Envelope.neg (hx : Envelope μ x G) : Envelope μ (fun i => -x i) G := by
  intro p
  simpa only [gramMoment,kernel,inner_neg_left,inner_neg_right,neg_neg] using hx p

lemma Envelope.sub (hu : Envelope μ u G) (hv : Envelope μ v H) :
    Envelope μ (fun i => u i-v i) (sumEnvelope G H) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

lemma envelope_zero (μ : Weights W) (I : Type) [Fintype I] :
    Envelope μ (fun _ => (0 : Vec I)) (fun _ => 1) := by
  intro p
  cases p <;> simp [gramMoment,kernel,Weights.avg_const]

end Slots

end Subthree.Frob
