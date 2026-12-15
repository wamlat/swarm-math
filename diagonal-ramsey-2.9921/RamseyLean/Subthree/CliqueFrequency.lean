import Subthree.CliqueThreshold

/-! A fixed ordered tuple is monochromatic with uniformly positive probability under the stronger initial atom bound. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace ES
variable {V : Type} [Fintype V] [DecidableEq V]
  {C : Colour V} {W Q S Y Z : Finset V} {μ : Weights V}
  {N k : ℕ} {j : Bool} {p a b c d t δ ε : ℝ}

open Frob Observe
open scoped Classical
variable {σ ρ : Weights V} {v : Fin k → V}

omit [DecidableEq V] in
lemma frequency_zero (C : Colour V) (j : Bool) (μ : Weights V) : frequency C j μ 0 = 1 := by
  have he (v : Fin 0 → V) : OrderedClique C j v := fun l => Fin.elim0 l
  unfold frequency flag
  simp only [he,ite_true,Weights.mean_const]

theorem frequency_lower (hd : 0 < d) (hu : d ≤ 1) (ha : 0 ≤ a)
    (hm : ∀ σ : Weights V, (∀ x, σ.mass x ≤ a) → mass σ (small C j σ d) ≤ 1/2)
    (k : ℕ) (μ : Weights V) (hμ : ∀ x, μ.mass x ≤ d^k*a) :
    lower d k ≤ frequency C j μ k := by
  induction k generalizing μ with
  | zero => rw [lower,frequency_zero]
  | succ k ih =>
    have h₁ := hm μ fun x => (hμ x).trans (mul_le_of_le_one_left ha (pow_le_one₀ hd.le hu))
    rw [lower,frequency_cons]
    apply half_mean h₁ (fun x => (draws k μ).mean_nonneg (fun v => (flag_mem _ _ _).1)) _
      (mul_nonneg (pow_nonneg hd.le _) (lower_pos hd _).le)
    intro x hx
    have hg : d ≤ degree C j μ x := le_of_not_ge
      (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))
    obtain ⟨σ,hσ⟩ := Ent.densityLaw μ fun y => (edge_mem C j y x).1
    rw [frequency_given hσ]
    simp only [pow_succ',mul_assoc] at hμ
    exact mul_le_mul (pow_le_pow_left₀ hd.le hg _) (ih σ (neighbor_atom hd hg hμ hσ))
      (lower_pos hd _).le (pow_nonneg (hd.le.trans hg) _)

end ES

end Subthree
