import Subthree.FitCutoff

/-! Produce a bounded linear image of the original rows with all the regression estimates. -/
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

variable {m : ℕ} {L₁ : Fin m → Matrix I I ℝ} {L₂ : Fin m → Matrix J J ℝ}

variable {v v' : Fin m → W → Vec I} {e e' : Fin m → W → Vec J}

variable {y' : W → Vec J}

variable {H : ℝ} {N : Matrix W W ℝ} {Z : Matrix W I ℝ}

structure Regression (μ : Weights W) (x w : W → Vec I) (P : Matrix I I ℝ)
    (N : Matrix W W ℝ) (n H K₁ ξ : ℝ) : Prop where
  image : ∃ A, Op A H ∧ w = projectRows A x
  iso : Isotropic (analysis μ w) n P
  op : Op (fit n (analysis μ w) N) K₁
  gain : n^2*ξ < (fit n (analysis μ w) N).trace

theorem regress (hx : Bounds μ x n D) (he : 0 < ε)
    (hp : N.PosSemidef) (hb : ‖N‖ ≤ 2*D)
    (hs : ε < ⟪analysis μ x * (analysis μ x)ᵀ,N⟫) :
    ∃ w P, Regression μ x w P N n (1/√(smallLevel D ε)) (fitLevel D ε) (ε/(4*D)) := by
  classical
  have hn := hx.power
  have hd := hx.pos
  obtain ⟨s⟩ := spectrum (analysis μ x) hn.le
  have hδ := smallLevel_pos hd he
  have hh := white_signal s hn hd he (hx.variance.analysis_op (by positivity))
    ((analysis_norm μ x).le.trans hx.energy) hp hb hs
  obtain ⟨F,hi,ho,hg⟩ := (white_covariance s hδ).fit_cut hn hd he hb hh
  let A := F*whitening s (smallLevel D ε)
  have ha : Op A (1/√(smallLevel D ε)) := by
    unfold A
    intro L _ M
    rw [Matrix.mul_assoc]
    exact ((hi.proj.bound _).trans_eq (one_mul _)).trans (whitening_op s hδ M)
  have ha' : analysis μ (projectRows A x) =
      analysis μ x * whitening s (smallLevel D ε) * F := by
    unfold A projectRows
    rw [analysis_map,Matrix.transpose_mul,hi.proj.symm,whitening,s.q.symm,Matrix.mul_assoc]
  refine ⟨projectRows A x,F,⟨A,ha,rfl⟩,?_,?_,?_⟩
  · rwa [ha']
  · rwa [ha']
  · rwa [ha']

theorem Detection.regression (h : Detection μ x v e n r D B ε) (he : 0 < ε) :
    ∃ w P, Regression μ x w P (observation μ v e) n (1/√(smallLevel D ε))
      (fitLevel D ε) (ε/(4*D)) :=
  regress h.prior he (observation_pos _ _ _) h.obs_norm h.test_matrix


end Localize

end Residual

end Subthree.Frob
