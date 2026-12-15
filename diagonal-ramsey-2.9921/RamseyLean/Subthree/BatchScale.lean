import Subthree.BlockProducts

/-! The ceiling of the natural batch size controls the cost in both dimension regimes. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}


variable {H : ℝ} {F : Matrix I I ℝ} {G : Matrix J J ℝ}
namespace Middle
open Quad (kron kron_transpose)
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k m : ℕ}

def scale (n d : ℝ) := 1/d+d/n

lemma scale_pos (hn : 0 < n) (hd : 0 < d) : 0 < scale n d := by
  unfold scale
  positivity

lemma scale_le (hn : 0 < n) (hd : 0 < d) : 1/d ≤ scale n d :=
  le_add_of_nonneg_right (by positivity)

lemma batch_rank (hn : 0 < n) (hd : 0 < d) (hk : k ≤ ⌈n/d^2⌉₊) :
    1/d*((k:ℝ)*d^2) ≤ scale n d*n := by
  have hu : (k:ℝ) ≤ n/d^2+1 :=
    (Nat.cast_le.mpr hk).trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ n/d^2)).le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (sq_nonneg d))
    (by positivity : 0 ≤ 1/d)).trans_eq ?_
  unfold scale
  field_simp

lemma batch_cost (hn : 0 < n) (hd : 0 < d) (hc : 0 ≤ c) (hC : 0 ≤ C) :
    (1+c/(⌈n/d^2⌉₊:ℝ))*(C*scale n d^2) ≤
      C*(scale n d^2 + 2*scale n d*(c*d/n)) := by
  let a := (⌈n/d^2⌉₊:ℝ)
  have hk : n/d^2 ≤ a := Nat.le_ceil _
  have ha : 1 ≤ a := by
    unfold a
    exact_mod_cast (show 1 ≤ ⌈n/d^2⌉₊ from Nat.ceil_pos.mpr (by positivity))
  have hp : 0 < a := zero_lt_one.trans_le ha
  have ht : scale n d / a ≤ 2*d/n := by
    rw [div_le_iff₀ hp]
    have h₁ : 1/d ≤ d/n*a := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ d/n))
      exact le_of_eq (by field_simp)
    have h₂ := le_mul_of_one_le_right (by positivity : 0 ≤ d/n) ha
    unfold scale
    rw [mul_div_assoc]
    linarith
  have hs := scale_pos hn hd
  calc
    _ = C*(scale n d^2 + scale n d*c*(scale n d/a)) := by dsimp [a]; ring
    _ ≤ C*(scale n d^2 + scale n d*c*(2*d/n)) := by gcongr
    _ = _ := by ring


end Middle

end Localize

end Residual

end Subthree.Frob
