import Subthree.DyadicCover

/-! Sum the dyadic estimates uniformly from the bottom and the top of the middle spectrum. -/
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

variable {l j N : ℕ}

variable [DecidableEq I] [DecidableEq J]

lemma cover_mass {A : Matrix J I ℝ} (s : Spectrum A 1)
    (hl : 2*l ≤ N) (hn : (2:ℝ)^N ≤ n) (hu : n < (2:ℝ)^(N+1)) :
    sliceMass s (band n l) ≤ ∑ j ∈ Ico l (N+1-l), sliceMass s (interval ((2:ℕ)^j)) := by
  unfold sliceMass
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (cover_bit hl hn hu _) (s.en i)


omit [DecidableEq I] [DecidableEq J] in
lemma sum_intervals {g : L → ℝ} {u : L → ℕ → ℝ} (hl : 2*l ≤ N) (hc : 0 ≤ C)
    (h : ∀ i, g i ≤ ∑ j ∈ Ico l (N+1-l), u i j)
    (hu : ∀ j ∈ Ico l (N+1-l), (∑ i, u i j) ≤ C*weight N j) :
    ∑ i, g i ≤ C*tailPrice l := by
  apply (sum_le_sum (s := univ) fun i _ => h i).trans
  rw [sum_comm]
  apply (sum_le_sum hu).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (weight_sum hl) hc

theorem geometric_mass (f : Fitted μ x J n r D B ε H K₁ ξ) (s : ∀ j, Spectrum (f.matrix j) 1)
    (hx : Projected μ x n q) (hr : 0 ≤ r) (hh : 0 < H) (ht : 0 ≤ K₁)
    (hl : 2*l ≤ N) (hn : (2:ℝ)^N ≤ n) (hu : n < (2:ℝ)^(N+1)) (hs : 2*ratio^l ≤ 1) :
    ∑ j, sliceMass (s j) (band n l) ≤ n^2*price r D B H K₁ q*tailPrice l := by
  have hp := price_nonneg (B := B) (H := H) hr
    (zero_le_one.trans f.detection.prior.unit) ht hx.positive
  refine sum_intervals (u := fun i j => sliceMass (s i) (interval ((2:ℕ)^j))) hl
    (mul_nonneg (sq_nonneg _) hp) (fun i => cover_mass (s i) hl hn hu) ?_
  intro j hj
  have hj' : j ≤ N := Nat.le_of_lt_succ ((mem_Ico.mp hj).2.trans_le (Nat.sub_le _ _))
  have hm : scale n (↑(2^j : ℕ)) ≤ weight N j^64 := by
    rw [Nat.cast_pow]
    exact middle_scale hn hj'
  have he := interval_mass (k := 2^j) f s (pow_pos (by decide) j) hx hh ht (weight_pos N j)
    (weight_small hs hj) hm
  rw [Nat.cast_pow] at he
  exact he

end Middle

end Localize

end Residual

end Subthree.Frob
