import Subthree.Restricted

/-! Entropy and exponential moments on both sides of a finite matrix. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset
variable {V W : Type} [Fintype V] [Fintype W] {μ : Weights W} {ν : Weights V}
  {L : W → V → ℝ} {u δ c : ℝ}

lemma bounded_change (ν : Weights V) {g : V → ℝ} (hg : ∀ i, |g i| ≤ 1) :
    ∃ ρ, AC ρ ν ∧ KL ρ ν ≤ 1 ∧ ∀ f : V → ℝ, ν.mean f = 0 →
      ρ.mean f = (1/2)*ν.mean (fun i => f i * g i) := by
  have h1 := ν.mean_le (fun i => (abs_le.mp (hg i)).2)
  have h0 : -1 ≤ ν.mean g := (ν.mean_const (-1)).symm.trans_le
    (ν.mean_mono (fun i => (abs_le.mp (hg i)).1))
  let T := fun i => 1+(1/2)*(g i - ν.mean g)
  have ht (i) : 0 ≤ T i := by unfold T; linarith only [h1,(abs_le.mp (hg i)).1]
  have hm : ν.mean T = 1 := by
    unfold T
    rw [Weights.mean_add,Weights.mean_const,Weights.mean_scale,Weights.mean_sub,Weights.mean_const]
    ring
  let ρ := ν.change T ht hm
  have ha : AC ρ ν := by
    intro i hi
    exact (ν.nonneg i).lt_of_ne (fun hz => by simp [ρ,Weights.change,← hz] at hi)
  refine ⟨ρ,ha,?_,?_⟩
  · apply le_trans _ (ρ.mean_const 1).le
    apply ρ.mean_except
    intro i hi
    have hp := ha i hi
    have ht' : 0 < T i := pos_of_mul_pos_right hi hp.le
    change log (ν.mass i*T i) - log (ν.mass i) ≤ 1
    have hu : T i ≤ 2 := by unfold T; linarith only [h0,(abs_le.mp (hg i)).2]
    rw [Real.log_mul hp.ne' ht'.ne']
    linarith only [log_le_sub_one_of_pos ht',hu]
  intro f hf
  have he : ρ.mean f = ν.mean (fun i => f i + (1/2)*(f i*g i - f i*ν.mean g)) := by
    apply sum_congr rfl
    intro i _
    simp only [ρ,Weights.change,T]
    ring
  rw [he,Weights.mean_add,Weights.mean_scale,Weights.mean_sub,Weights.mean_right,hf]
  ring

def action (ν : Weights V) (L : W → V → ℝ) (g : V → ℝ) (i : W) :=
  ν.mean (fun y => L i y * g y)

def adjoint (μ : Weights W) (L : W → V → ℝ) (g : W → ℝ) (y : V) :=
  μ.mean (fun i => L i y * g i)

namespace Restricted
variable (h : Restricted μ ν L u δ c)
include h

theorem entropy {σ : Weights W} {ρ : Weights V} (hs : AC σ μ) (hr : AC ρ ν) :
    (c/2) * σ.mean (fun i => ρ.mean (L i)) ≤ KL σ μ + B u δ ρ ν + 2 := by
  have hh := gibbs hs (fun i => (c/2)*ρ.mean (L i)-B u δ ρ ν)
  rw [Weights.mean_sub,Weights.mean_const,Weights.mean_scale] at hh
  linarith only [hh,h.exponential ρ hr]

lemma forward {g : V → ℝ} (hg : ∀ i, |g i| ≤ 1) :
    μ.mean (fun i => exp ((c/4)*action ν L g i)) ≤ 3*exp (2*C u δ) := by
  obtain ⟨ρ,ha,hk,hf⟩ := bounded_change ν hg
  have hB : B u δ ρ ν ≤ 2*C u δ := by
    unfold B; linarith only [mul_le_mul_of_nonneg_left hk h.const.le]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.exponential ρ ha) (exp_pos (2*C u δ)).le)
  rw [← Weights.mean_right]
  apply μ.mean_mono
  intro i
  rw [← exp_add,exp_le_exp,hf _ (h.centred i)]
  unfold action
  linarith only [hB]

lemma reverse {g : W → ℝ} (hg : ∀ i, |g i| ≤ 1) :
    ν.mean (fun y => exp ((1/K u δ c)*adjoint μ L g y)) ≤ exp 1 := by
  apply dual
  intro ρ hr
  rw [Weights.mean_scale,one_div,inv_mul_le_iff₀ h.cost,add_comm (KL _ _)]
  apply le_trans _ (h.transpose ρ hr)
  unfold adjoint
  rw [ρ.mean_comm μ (fun y i => L i y * g i)]
  apply μ.mean_mono
  intro i
  rw [Weights.mean_right]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg i)

end Restricted
end Subthree.Ent

