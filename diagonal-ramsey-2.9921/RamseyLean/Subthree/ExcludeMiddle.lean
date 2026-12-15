import Subthree.GeometricMass

/-! Choose the logarithmic cutoff and exclude every fitted family above an explicit size. -/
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

theorem exclude (f : Fitted μ x J m r D B ε H K₁ ξ) (hx : Projected μ x m q)
    (hr : 0 ≤ r) (hh : 0 < H) (ht : 0 ≤ K₁) (hs : 2*ratio^l ≤ 1)
    (hl : price r D B H K₁ q*tailPrice l ≤ ξ/2) (hm : 2^(2*l) ≤ m) :
    ¬ f.Middle ((2:ℝ)^l) (1/(2:ℝ)^l) := by
  intro he
  let N := Nat.log 2 m
  have hp : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hn : 2*l ≤ N := (Nat.le_log_iff_pow_le (by decide) hp.ne').mpr hm
  have h₁ : (2:ℝ)^N ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
  have h₂ : (m:ℝ) < (2:ℝ)^(N+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  let s (j : Fin f.m) : Spectrum (f.matrix j) 1 := Classical.choice
    (spectrum (f.matrix j) zero_le_one)
  have hu := geometric_mass f s hx hr hh ht hn h₁ h₂ hs
  rw [mul_assoc] at hu
  exact (he s).not_ge (hu.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg _)))


end Middle

end Localize

end Residual

end Subthree.Frob
