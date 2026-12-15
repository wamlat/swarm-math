import Subthree.CliqueFrequency

/-! The clique probability bound is uniform under every fixed multiplicative enlargement of the atom bound. -/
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

lemma scaled_atoms (hc : 0 < c) (hd : 0 < d) (k : ℕ) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, M * exp (-c*N) ≤ d^k * exp (-(c/2)*N) := by
  have ht := (decays (show -(c/2) < 0 by linarith) 0).const_mul M
  simp only [sub_zero,mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (pow_pos hd k))] with N h
  have he := mul_le_mul_of_nonneg_right h (exp_pos (-(c/2)*N)).le
  rw [mul_assoc,← exp_add,show -(c/2)*N + -(c/2)*N = -c*N by ring] at he
  exact he

theorem many_cliques (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ (k : ℕ) (M : ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Colour V) (μ : Weights V),
    C.Bad univ N N → (∀ x, μ.mass x ≤ M*exp (-c*N)) →
    ∀ j, lower d k ≤ frequency C j μ k := by
  obtain ⟨d,hd⟩ := density_bound (half_pos hc)
  refine ⟨d,hd.pos,?_⟩
  intro k M
  filter_upwards [hd.holds,scaled_atoms hc hd.pos k M] with N hh he
  intro V _ _ C μ hb hμ j
  exact frequency_lower hd.pos (hd.half.trans (by norm_num)) (exp_pos _).le
    (fun σ hσ => hh C σ hb hσ j) k μ (fun x => (hμ x).trans he)

end ES

end Subthree
