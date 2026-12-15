import Subthree.CoordinateCut

/-! A positive approximation may be chosen on the original active coordinates. Every dominated rank-one summand inherits that support. -/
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

structure Cap (μ : Weights W) (M T : W → Matrix I I ℝ) (m k : ℕ) (c d : ℝ) : Prop where
  pos : ∀ i, (T i).PosSemidef
  trace : ∀ i, (T i).trace ≤ c
  diag : ∃ S : Finset I, S.card ≤ k*m ∧ ∀ i j, j ∉ S → T i j j = 0
  err : μ.mean (fun i => ‖M i-T i‖^2) ≤ d

theorem cap_exists {y : V → Vec I} (hs : Occupies y m k)
    (h : Near ν (Weighted.flip R) μ y c d) :
    ∃ T, Cap μ (answer ν (Weighted.flip R) y) T m k c d := by
  obtain ⟨S,hS,hy⟩ := hs
  obtain ⟨P,hp,ht,he⟩ := h
  refine ⟨fun i => onSet S (P i),fun i => onSet_pos (hp i) S,
    fun i => (onSet_trace (hp i) S).trans (ht i),⟨S,hS,fun i j hj => ?_⟩,?_⟩
  · simp [onSet_entry,hj]
  exact (μ.mean_mono fun i => pow_le_pow_left₀ (norm_nonneg _)
    (onSet_error S (P i) (onSet_answer ν R S y hy i)) 2).trans he

variable {M T : W → Matrix I I ℝ}

lemma Cap.dominated (h : Cap μ M T m k c d) (hx : ∀ i, (T i - dyad (x i)).PosSemidef) :
    Occupies x m k ∧ ∀ i, ‖x i‖ ≤ √c := by
  obtain ⟨S,hs,hq⟩ := h.diag
  refine ⟨⟨S,hs,fun i j hj => ?_⟩,fun i => ?_⟩
  · have hu := (hx i).diag_nonneg (i := j)
    rw [Matrix.sub_apply,dyad_entry,hq i j hj] at hu
    nlinarith only [hu]
  have ht := (hx i).trace_nonneg
  rw [Matrix.trace_sub,dyad_trace] at ht
  exact Real.le_sqrt_of_sq_le ((sub_nonneg.mp ht).trans (h.trace i))

end Quad
end Subthree.Frob
