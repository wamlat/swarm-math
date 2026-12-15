import Subthree.SamplingCombine

/-! Successive sampling for any length allowed by the initial atom bound. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

open Averaging ES
variable [DecidableEq V] {C : Colour V} {j : Bool} {S : Finset V}

theorem clique_sample (hd : 0 < d) (hh : d ≤ 1/2) (ha : 0 ≤ a)
    (hm : ∀ μ : Weights V, (∀ x, μ.mass x ≤ a) → mass μ (small C j μ d) ≤ 1/2)
    (k : ℕ) (ρ : Weights V) (hρ : ∀ x, ρ.mass x ≤ d^k*a) :
    ∃ π₀ : Weights (Fin k → V), Sample π₀ ρ C j (k * log d⁻¹) := by
  induction k generalizing ρ with
  | zero =>
    exact ⟨draws 0 ρ,fun u => Fin.elim0 u,fun _ _ =>
      ⟨fun u => Fin.elim0 u,fun u => Fin.elim0 u⟩⟩
  | succ k ih =>
    have hu := hh.trans (by norm_num : (1:ℝ)/2 ≤ 1)
    have ht := hm ρ fun x => (hρ x).trans
      (mul_le_of_le_one_left ha (pow_le_one₀ hd.le hu))
    obtain ⟨θ,hθ,hs⟩ := next_law hd hh ht
    have he (x : V) : ∃ path : Weights (Fin k → V), 0 < θ.mass x →
        Sample path (cutLaw ρ (C.cut univ j x)) C j (k * log d⁻¹) := by
      by_cases hx : 0 < θ.mass x
      · have hl (v : V) : ρ.mass v ≤ d*(d^k*a) := by
          rw [← mul_assoc,← pow_succ']
          exact hρ v
        obtain ⟨path,hπ⟩ := ih _ (cut_atoms hd (hs x hx) hl)
        exact ⟨path,fun _ => hπ⟩
      exact ⟨draws k ρ,fun h => (hx h).elim⟩
    choose κ hκ using he
    have hp : 0 ≤ log d⁻¹ := log_nonneg ((one_le_inv₀ hd).mpr hu)
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ⟨branch θ κ,combine hd (by positivity) hθ hs hκ⟩


end Sampling

end Subthree
