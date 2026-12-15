import Subthree.SumError

/-! Combine the positive approximation, trace truncation and directional residuals into one uniform approximation. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

open Ent.Normal
variable [DecidableEq I] {P Q : Matrix I I ℝ} {v : Vec I} {c d : ℝ} {k m : ℕ}

namespace Partition
open Observe
variable {M T : W → Matrix I I ℝ} {z : W → W} {η : ℝ}

variable {l : ℕ} {G : Type} [NormedAddCommGroup G]

variable [DecidableEq W] {h : ℝ}

def Approximates (μ : Weights W) (M : W → Matrix I I ℝ) (m k l : ℕ) (C ε : ℝ) :=
  ∃ u : Fin l → W → Vec I, (∀ j, SG μ (scaleUp m (u j)) m k C) ∧
    μ.mean (fun i => ‖M i - ∑ j, dyad (u j i)‖^2) ≤ ε

theorem approximation (hc : 0 ≤ c) (ht : 0 < t) (hh : 0 < h) (hl : c ≤ l*h)
    (hm : 0 < m) (he : 0 < η) (H : Cap μ M T m k c (t^2))
    (hu : ∀ z, info μ z ≤ η*m*c → energy μ M z ^ 2 ≤ t^4)
    (herr : 3 * (t^2 + h*c + (l:ℝ)^2 * (18*c*t)) ≤ ε) :
    Approximates μ M m k l (constant η (√c)) ε := by
  choose q hq hq' using fun i => trace_approximation (H.pos i) hh ((H.trace i).trans hl)
  let x (j : Fin l) (i : W) := q i j
  have hx (j : Fin l) (i : W) : (T i - dyad (x j i)).PosSemidef := hq i j
  have hb (j : Fin l) := H.dominated (hx j)
  choose Z hZ hsg using fun j : Fin l => residual μ (hb j).2 (hb j).1 he hm
  let u (j : Fin l) := noise μ (Z j) (x j)
  refine ⟨u,hsg,?_⟩
  have h₁ := sum_error μ (fun j i => dyad (x j i) - dyad (u j i))
    (fun j => ray_error H ht.le hc (hx j) (hu (Z j) (by simpa [Real.sq_sqrt hc] using hZ j)))
  have h₂ : μ.mean (fun i => ‖T i - ∑ j, dyad (x j i)‖^2) ≤ h*c :=
    μ.mean_le fun i => (hq' i).trans (mul_le_mul_of_nonneg_left (H.trace i) hh.le)
  have h₃ := μ.mean_mono fun i => triple (M i - T i) (T i - ∑ j, dyad (x j i))
    (∑ j, (dyad (x j i) - dyad (u j i)))
  simp only [sum_sub_distrib,sub_add_sub_cancel,Weights.mean_scale,Weights.mean_add] at h₁ h₃
  exact h₃.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add H.err h₂) h₁)
    (by norm_num)).trans herr)


end Partition

end Quad
end Subthree.Frob
