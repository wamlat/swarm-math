import Subthree.StretchNorm

/-! A correction supported in a low-dimensional subspace is inexpensive after contraction. -/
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

open Residual.Localize
variable {P Q : Matrix I I ℝ}

lemma Envelope.square (hx : Envelope μ x G) : gramMoment μ x 2 ≤ (G 2 + 1)^2 := by
  apply (hx 2).trans
  nlinarith only [hx.nonneg 2,sq_nonneg (G 2)]

lemma supported_cost (h : Op Z c) (hf : Op (front Z e) c) (hc : 0 ≤ c)
    {v : W → Vec J} (hx : Envelope μ x G) (hv : Envelope μ v H)
    (hp : IsProj P) (hs : ∀ i, P*x i = x i) (hm : ‖P‖ ≤ M) :
    energy μ (fun i => Z*Tensor.box e (x i) (v i)) ≤
      c*(c*M)*(productEnvelope G H 2 + 1) := by
  classical
  have hb := hx.box hv e
  have hu := (stretch_size hf P).trans (mul_le_mul_of_nonneg_left hm hc)
  have hd := add_nonneg (hb.nonneg 2) zero_le_one
  have he := image_energy (stretch_bound h hc e hp) hc hu hd hb.square
  simpa only [energy,Matrix.mul_assoc,stretch_box,hs] using he

lemma range_size (hp : IsProj P) (hm : 1 ≤ M)
    (h : P.trace ≤ a*M^2 + 1) (ha : 0 ≤ a) :
    ‖P‖ ≤ (a+1)*M := by
  have hn := zero_le_one.trans hm
  apply le_of_sq_le_sq _ (by positivity)
  rw [projection_norm hp,mul_pow]
  apply h.trans
  have he : a+1 ≤ (a+1)^2 := le_self_pow₀ (by linarith) (by decide)
  apply le_trans _ (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  rw [add_mul,one_mul]
  exact add_le_add le_rfl (one_le_pow₀ hm)

end Slots

end Subthree.Frob
