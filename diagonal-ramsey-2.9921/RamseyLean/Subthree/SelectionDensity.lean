import Subthree.SelectionDeficit

/-! Bookkeeping for density changes under restriction and for the high pivot event. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

open ES
variable [DecidableEq W] [DecidableEq V] {A : Finset V} {B : Finset W}

variable {ξ : ℝ}

omit [DecidableEq W] in
lemma joint_density (h : Ent.Density σ ρ a) (h' : Ent.Density ρ μ b) :
    Ent.Density σ μ (a+b) := by
  refine ⟨add_nonneg h.nn h'.nn,?_⟩
  intro w
  rw [exp_add,mul_assoc]
  exact (h.bound w).trans (mul_le_mul_of_nonneg_left (h'.bound w) (exp_pos _).le)

omit [DecidableEq W] in
lemma greater_density (h : Ent.Density σ μ a) (hle : a ≤ b) : Ent.Density σ μ b :=
  ⟨h.nn.trans hle,fun w => (h.bound w).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (μ.nonneg w))⟩

lemma restricted_density (h : Ent.Density σ μ a) (hm : ξ ≤ mass σ B) (he : 0 < ξ) :
    Ent.Density (cutLaw σ B) μ (log ξ⁻¹ + a) :=
  joint_density (density_cut hm he) h

lemma high_support (h : 0 < mass μ (high univ f a)) :
    ∀ w, 0 < (cutLaw μ (high univ f a)).mass w → a ≤ f w := by
  intro w hw
  have hp := mul_pos hw h
  rw [cut_point] at hp
  by_contra hn
  simp [high,hn] at hp

omit [DecidableEq W] in
lemma high_pivots (hd : 0 ≤ D) (he : 0 < ξ) (hm : 0 < M) (hf : ∀ w, f w ≤ M)
    (h : D + 5*ξ ≤ μ.mean f) : ξ/M ≤ mass μ (high univ f (D+4*ξ)) := by
  have hu := truncate μ univ f (by positivity : 0 ≤ D+4*ξ) hf
  rw [mass_univ,mul_one] at hu
  rw [div_le_iff₀' hm]
  change μ.mean f ≤ _ at hu
  linarith only [h,hu]


end Averaging

end Subthree
