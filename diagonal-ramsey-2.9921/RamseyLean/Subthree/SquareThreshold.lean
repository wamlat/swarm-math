import Subthree.SquareSplit

/-! Choose a fixed reciprocal spectral scale before invoking any finite-dimensional test. -/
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

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

open Padded (slot)
variable {k l : ℕ}

lemma square_threshold (hd : 0 ≤ D) (hb : 0 ≤ B) (he : 0 < ε) (C : ℝ) :
    ∃ (δ : ℝ) (k : ℕ), 0 < δ ∧ C^2 ≤ δ*k ∧ 2*√((D+B)*(δ*C^2)) ≤ ε/2 := by
  let δ := (ε/4)^2/(1+(D+B)*C^2)
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (C^2/δ)
  refine ⟨δ,k,hp,((div_lt_iff₀' hp).mp hk).le,?_⟩
  have hu : (D+B)*(δ*C^2) ≤ (ε/4)^2 := by
    have heq : δ*(1+(D+B)*C^2) = (ε/4)^2 := div_mul_cancel₀ _ (by positivity)
    linarith only [hp,heq]
  linarith only [(Real.sqrt_le_sqrt hu).trans_eq (Real.sqrt_sq (by positivity))]

def LimitedTest (μ : Weights W) (x : W → Vec I) (k l : ℕ) (C B ε : ℝ) :=
  ∀ {J : Type} [Fintype J] (y : W → Vec J), Fintype.card J ≤ k*l →
    Quad.Fit μ y l C B → (l:ℝ)*triple μ x y y ≤ ε

def SquareTest (μ : Weights W) (x : W → Vec I) (l : ℕ) (C B ε : ℝ) :=
  ∀ {J : Type} [Fintype J] (y : W → Vec J),
    Quad.Fit μ y l C B → (l:ℝ)*triple μ x y y ≤ ε

theorem remove_dimension (hx : gramMoment μ x 4 ≤ D) (hd : 0 < δ)
    (hk : C^2 ≤ δ*k) (he : 2*√((D+B)*(δ*C^2)) ≤ ε/2)
    (h : LimitedTest μ x k l C B (ε/2)) : SquareTest μ x l C B ε := by
  classical
  intro J _ y hy
  obtain ⟨s⟩ := spectrum (analysis μ y)ᵀ (show (0:ℝ) ≤ 1 by norm_num)
  have hi := thin_dimension s hd hy.power hy.length hk
  have hle := h _ (by exact_mod_cast hi : Fintype.card (keep s.d (δ/l)) ≤ k*l)
    (thin_fit s (δ/l) hy)
  exact (thin_error s hx hy hd).trans ((add_le_add hle he).trans_eq (by ring))


end Localize

end Residual

end Subthree.Frob
