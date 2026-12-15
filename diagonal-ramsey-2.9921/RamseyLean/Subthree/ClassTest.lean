import Subthree.ClassEntropy

/-! An entropy bound for a factored finite random test localized to
an arbitrary set of columns, with no lower bound on its probability. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset
variable {W V Z I : Type} [Fintype W] [Fintype V] [Fintype Z] [Fintype I]
  {μ : Weights W} {ν : Weights V} {γ : Weights Z} {L : W → V → ℝ}
  {f : W → ℝ} {g : V → ℝ} {b : ℝ}
variable {σ : Weights W} {u v : Z → ℝ} {r t c : ℝ}
variable {a : W → Z → ℝ} {d : V → Z → ℝ}
variable {T : W → ℝ}

theorem ProductBound.on_class (h : ProductBound μ ν L b) (hs : AC σ μ)
    (s : V → Prop) [DecidablePred s] (hc : 0 ≤ c) (ha : RowTilt γ a T)
    (h0 : ∀ y z, 0 ≤ d y z) (h1 : ∀ y z, d y z ≤ 2) :
    ν.mean (fun y => if s y then σ.mean (fun i =>
      L i y * γ.mean (fun z => a i z * d y z)) else 0) ≤
        b * (exp (-c) + ν.mean (fun y =>
          if s y then 6 + 2*KL σ μ + 2*σ.mean T + 2*c else 0)) := by
  let e (y : V) (z : Z) := if s y then d y z else 0
  let r (i : W) (z : Z) := likelihood σ μ i * a i z
  have he (y : V) (z : Z) : 0 ≤ e y z := by
    unfold e
    split
    · exact h0 y z
    · exact le_rfl
  have hr (i : W) (z : Z) : 0 ≤ r i z := mul_nonneg (likelihood_nn _ _ _) (ha.nonneg i z)
  have hh := h.penalty γ hr he c
  rw [μ.mean_comm ν (fun i y => L i y * γ.mean (fun z => r i z * e y z)),
    μ.mean_comm ν (fun i y => γ.mean (fun z => xlog (r i z * e y z)) +
      c * γ.mean (fun z => r i z * e y z))] at hh
  refine le_trans (le_of_eq ?_) (hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (ν.mean_mono ?_)) h.pos.le))
  · apply congrArg ν.mean
    funext y
    by_cases hy : s y
    · simp only [hy,ite_true,e,r]
      exact (cell_move hs a (d y) γ (fun i => L i y)).symm
    simp [hy,e,Weights.mean_const]
  intro y
  by_cases hy : s y
  · simp only [hy,ite_true,e,r]
    exact ha.column hs hc (h0 y) (h1 y)
  simp [hy,e,Weights.mean_const,xlog_zero]

end Subthree.Ent
