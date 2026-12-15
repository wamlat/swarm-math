import Subthree.SamplingBlockRisk

/-! Uniform simultaneous control across all blocks by summing the integrated failure bounds. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

variable {f : V → ℝ} {B h : ℝ}
  {τ : Fin k → (Fin k → V) → Weights V} {S : Finset (Fin k)}

variable {W : Type} [Fintype W] {η : Weights W}
  {L : Weights (Fin (k*m) → V)} {Q : Fin (k*m) → (Fin (k*m) → V) → Weights V}
  {X : W → V → ℝ} {z : W → ℝ} {δ : ℝ}

variable {I : Type} [Fintype I]

lemma hit_union {P : Prop} {F : I → Prop} (h : P → ∃ r, F r) :
    hit P ≤ ∑ r, hit (F r) := by
  by_cases hp : P
  · obtain ⟨r,hr⟩ := h hp
    apply le_trans _ (single_le_sum (f := fun r => hit (F r))
      (fun _ _ => (hit_mem _).1) (mem_univ r))
    rw [hit_one hr]
    exact (hit_mem _).2
  rw [hit_zero hp]
  exact sum_nonneg fun _ _ => (hit_mem _).1

lemma risk_union {P : V → W → Prop} {F : I → V → W → Prop}
    (hh : ∀ v i, P v i → ∃ r, F r v i) (hr : ∀ r, risk μ η (F r) ≤ δ) :
    risk μ η P ≤ (Fintype.card I:ℝ)*δ := by
  apply (μ.mean_mono fun v => η.mean_mono fun i => hit_union (hh v i)).trans
  simp only [Labels.mean_fin]
  apply (sum_le_sum (s := (univ : Finset I)) fun r _ => hr r).trans
  rw [sum_const,nsmul_eq_mul,card_univ]

theorem all_blocks (hp : Process L ρ D)
    (hm : 0 < m) (he : 0 < ε) (hb : 0 < B)
    (hf : ∀ i v, |X i v| ≤ B)
    (hx : ∀ σ, Ent.Density σ ρ D → η.mean (fun i => (σ.mean (X i) - z i)^2) ≤ δ) :
    risk L η (fun v i => ¬ ∀ r, |block (uniform hm) r v (X i) - z i| ≤ ε^2) ≤
      k * (fluctuation m B ε + 4/ε^4 * δ) := by
  unfold Process at hp
  choose Q hQ using hp
  have hh := risk_union (F := fun r v i => ε^2 < |block (uniform hm) r v (X i) - z i|) (P := fun v i => ¬ ∀ r, |block (uniform hm) r v (X i) - z i| ≤ ε^2)
    (fun _ _ h => by simpa only [not_forall,not_le] using h)
    (block_risk hQ hm he hb hf hx)
  simpa only [Fintype.card_fin] using hh


end Sampling

end Subthree
