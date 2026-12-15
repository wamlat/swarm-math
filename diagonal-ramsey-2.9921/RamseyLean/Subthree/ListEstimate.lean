import Subthree.ListCharge

/-! Explicit decay of the squared list signal under the interpolation hypotheses. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

open Ent Observe
variable {x y : W → Vec I} {f : W → ℝ} {n m : ℕ}

variable {σ : Weights (Fin n → W)} {R₀ : Matrix (Fin n → W) (Fin n → W) ℝ}
  {C : ℝ}

variable {N B : ℝ} {u₀ : (Fin n → W) → Vec J} {y₀ : (Fin n → W) → Vec I}
  {T : Coeff (Fin n → W) J I} {P : Finset ℕ}

variable {L₀ : ℝ}

structure Budget (μ : Weights W) (N B L₀ : ℝ) (m : ℕ)
    (y : (Fin n → W) → Vec I) (u : (Fin n → W) → Vec J)
    (T : Coeff (Fin n → W) J I) (P : Finset ℕ) : Prop where
  nonneg : 0 ≤ B
  dimension : (Fintype.card J:ℝ) ≤ B*N^2*L₀^6
  input : energy (draws n μ) u ≤ B*(n*N)
  output : energy (draws n μ) y ≤ B*(n*N)
  degree : ∀ i ∈ P, i ≤ m
  coefficients : ∑ i ∈ P, (draws n μ).mean (fun w => ‖T i w‖^2) ≤ B*(n*N)/L₀
  changes : Changes y u T P

def listPrice (B C c : ℝ) (m : ℕ) :=
  2*((8*B+16*B*(m+1)+1+C)/c)*B + 4*(C+C/c)*(m.factorial*B)

lemma Schedule.fee_total (h : Schedule n N s L₀ m)
    (hb : Budget μ N B L₀ m y₀ u₀ T P) (hC : 0 ≤ C) :
    fee (Fintype.card J) (energy (draws n μ) u₀) (s^2) (ratio L₀)+n^2*C ≤
      (8*B+16*B*(m+1)+1+C)*(n*N/s) := by
  rw [add_mul,mul_comm C]
  exact add_le_add (h.fee_bound hb.nonneg (Nat.cast_nonneg _) hb.dimension
    (energy_nonneg _ _) hb.input) (mul_le_mul_of_nonneg_right h.square hC)

theorem Schedule.estimate (h : Schedule n N s L₀ m) (hx : Source μ x N c C)
    (hb : Budget μ N B L₀ m y₀ u₀ T P) :
    signal μ x y₀ ^ 2 ≤ listPrice B C c m*(n*N)^2/s := by
  have hn := h.size
  have hs := h.pos
  have hc := hx.rate
  have hC := hx.cost
  have hB := hb.nonneg
  have hu := h.fee_total hb hC
  have hv := h.charge_bound hb.nonneg hb.degree hb.coefficients
  apply (hx.pairing h.length hb.changes (sq_pos_of_pos hs) h.ratio_pos h.ratio_small).trans
  have he := mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu hc.le)
    zero_le_two) hb.output (energy_nonneg _ _) (by positivity)
  have ht := mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 4*((C+C/c)*(n*N)))
  exact (add_le_add he ht).trans_eq (by unfold listPrice; ring)


end Coupling

end Subthree.Frob
