module

public import Overlaps.Factors

/-! Derive the three regularity estimates from variations in one coordinate. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cert
open Real Finset
variable {V : Type} [Fintype V] {p r ξ U : ℝ} {n : ℕ}

lemma weighted_bound (μ : Weights V) {f g : V → ℝ} (hU : 0 < U)
    (hg : ∀ i, 0 ≤ g i)
    (h : ∀ i, 0 < μ.mass i → μ.mass i * U * f i ≤ g i)
    {B : ℝ} (hb : ∑ i, g i ≤ U*B) : μ.mean f ≤ B := by
  apply le_of_mul_le_mul_left _ hU
  rw [Weights.mean, mul_sum]
  apply le_trans _ hb
  apply sum_le_sum
  intro i _
  rw [← mul_assoc, mul_comm U]
  rcases (μ.nonneg i).eq_or_lt with h0|h0
  · rw [← h0,zero_mul,zero_mul]; exact hg _
  · exact h i h0

lemma power_comparison {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z)
    (hr : 0 < r) (hξ : 0 < ξ)
    (h : x ≤ U * exp (r*log y - r*log z)) (hU : 0 < U) :
    (x/U)^(1/(2*r*(1+ξ))) ≤ (y/z)^(1/(2*(1+ξ))) := by
  rw [← mul_sub, ← Real.log_div hy.ne' hz.ne', mul_comm U] at h
  apply le_trans (Real.rpow_le_rpow (div_nonneg hx hU.le)
    ((div_le_iff₀ hU).mpr h) (by positivity : 0 ≤ 1/(2*r*(1+ξ))))
  rw [Real.rpow_def_of_pos (exp_pos _), Real.log_exp, Real.rpow_def_of_pos (div_pos hy hz)]
  apply le_of_eq
  congr 1
  field_simp

namespace Arm
variable (A : Arm V p r) (μ : Weights V) (c : V → ℝ)

structure Stationary (n : ℕ) (ξ U : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ c i
  mass : ∀ i, μ.mass i * U = c i * factor p A.H n A.ν A.β i
  move : ∀ ν' : Weights V, (∀ i, A.ν.mass i = 0 → ν'.mass i = 0) →
    ∀ b ∈ Set.Icc (0:ℝ) 1, (∑ i, c i * factor p A.H n ν' b i) ≤
      U * exp (ν'.penaltyLog r ξ - A.ν.penaltyLog r ξ)

namespace Stationary
variable {A μ c} (h : A.Stationary μ c n ξ U) (hU : 0 < U) (hn : 1 < n)

include h hU hn in
lemma active (i : V) (hi : 0 < μ.mass i) : 0 < A.Δ i := by
  by_contra! e
  have he := h.mass i
  have he' : A.ν.excess A.H p A.β i ≤ 0 := e
  rw [factor,max_eq_right he',mul_zero,zero_pow (by omega : n ≠ 0),mul_zero] at he
  exact (mul_pos hi hU).ne' he

include h hU hn in
lemma variance :
    μ.mean (fun i => (A.ratio i-1)^2) ≤ 2/((n:ℝ)-1) := by
  apply (μ.maximal_shift c A.Δ hn A.bp A.bl hU h.nonneg h.mass ?_).2
  intro b hb
  have hm := h.move A.ν (fun _ he => he) b hb
  rw [sub_self, Real.exp_zero, mul_one] at hm
  simpa only [Δ,Weights.excess,sub_add_cancel] using
    (show (∑ i, c i * (b * max (A.ν.mean (A.H i)-p-b) 0)^n) ≤ U from hm)

include h hU hn in
lemma dominate (hξ : 0 < ξ) (hr : 0 < r) (hbig : 2*r*(1+ξ) ≤ n) :
    A.ν.Dominates (A.ν.escort (1+ξ)) := by
  have hξ' : 0 < 1+ξ := by linarith
  have hb := A.bp
  let C := fun i => c i * A.β^n
  have hC : ∀ i, 0 ≤ C i := fun i => mul_nonneg (h.nonneg i) (pow_nonneg hb.le _)
  have eq (i : V) (ν : Weights V) : C i * (max (ν.mean (A.H i) - (p+A.β)) 0)^n =
      c i * factor p A.H n ν A.β i := by
    unfold C factor Weights.excess
    rw [sub_add_eq_sub_sub, mul_assoc, mul_pow]
  apply μ.subset_bound_supported A.ν A.H C (u := p+A.β)
    (r := 1/(2*r*(1+ξ))) hξ' (by positivity) _ (by omega : 0 < n) hU hC
  · intro i; rw [eq,h.mass]
  · intro ν' hs
    have hm := h.move ν' hs A.β ⟨A.bp.le,A.bl.le⟩
    unfold Weights.rowSum
    simp_rw [eq]
    exact power_comparison (sum_nonneg (fun i _ => mul_nonneg (h.nonneg i)
      (pow_nonneg (mul_nonneg hb.le (le_max_right _ _)) n)))
      (ν'.powerSum_pos _) (A.ν.powerSum_pos _) hr hξ hm hU
  · rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity),one_mul]
    exact hbig

include h hU hn in
lemma unit (hξ : 0 < ξ) (v : V) (hv : 0 < μ.mass v) :
    μ.mean (fun i => A.gain n 1 i v) ≤ unitBound p r ξ := by
  have hd := h.active hU hn v hv
  let ν' := A.tilted v hd 1 zero_le_one le_rfl
  have hm := h.move ν' (A.tilted_support hd zero_le_one le_rfl) A.β ⟨A.bp.le,A.bl.le⟩
  rw [show ν'.penaltyLog r ξ - A.ν.penaltyLog r ξ = _ from
    A.change_cost hd zero_le_one le_rfl ξ] at hm
  apply le_trans _ (A.charge_le hd hξ)
  apply weighted_bound μ hU _ _ hm
  · intro i
    exact mul_nonneg (h.nonneg i) (pow_nonneg (mul_nonneg A.bp.le (le_max_right _ _)) n)
  · intro i hi
    unfold ν'
    rw [h.mass, A.change_factor hd zero_le_one le_rfl (by omega : 0 < n) (h.active hU hn i hi),
      mul_assoc]

include h hU hn in
lemma regular (hξ : 0 < ξ) (hbig : 2*r*(1+ξ) ≤ n) : A.Regular μ n ξ :=
  ⟨h.active hU hn,h.variance hU hn,fun hr => h.dominate hU hn hξ hr hbig,h.unit hU hn hξ⟩

end Stationary
end Arm
end Overlaps.Cert
