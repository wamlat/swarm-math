import Subthree.CliqueFlag

/-! Conditioning on the first vertex, reweighting the tail by the incident edges gives an exact recursion. -/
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

omit [Fintype V] in
lemma flag_cons (C : Colour V) (j : Bool) (x : V) (v : Fin k → V) :
    flag C j (Observe.cons x v) = (∏ l, edge C j (v l) x) * flag C j v := by
  by_cases h : ∀ l, C.Adj j (v l) x
  · have he : ∏ l, edge C j (v l) x = 1 :=
      prod_eq_one (fun l _ => ite_eq_left (h l))
    have ho : OrderedClique C j (Observe.cons x v) ↔ OrderedClique C j v :=
      (ordered_cons _ _ _ _).trans (and_iff_left h)
    rw [he,one_mul]
    simp only [flag,ho]
  have h₀ : ∏ l, edge C j (v l) x = 0 := by
    obtain ⟨l,hl⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ l) (by simp [edge,hl])
  simp [h₀,flag,ordered_cons,h]

omit [DecidableEq V] in
lemma weighted_draws {f : V → ℝ} (h : Ent.DensityLaw μ σ f) (g : (Fin k → V) → ℝ) :
    (draws k μ).mean (fun v => (∏ l, f (v l))*g v) = (μ.mean f)^k * (draws k σ).mean g := by
  unfold Weights.mean
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  change (∏ l, μ.mass (w l)) * ((∏ l, f (w l)) * g w) =
    (μ.mean f)^k * ((∏ l, σ.mass (w l)) * g w)
  rw [← mul_assoc,← prod_mul_distrib,← mul_assoc,mul_comm ((μ.mean f)^k)]
  simp only [h.masses,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

omit [DecidableEq V] in
lemma frequency_cons (C : Colour V) (j : Bool) (μ : Weights V) (k : ℕ) :
    frequency C j μ (k+1) =
      μ.mean fun x => (draws k μ).mean fun v => flag C j (Observe.cons x v) := by
  rw [frequency,Coupling.draws_cons_mean,Weights.mean_comm]

lemma frequency_given {x : V} (h : Ent.DensityLaw μ σ (fun y => edge C j y x)) (k : ℕ) :
    (draws k μ).mean (fun v => flag C j (Observe.cons x v)) =
      degree C j μ x ^ k * frequency C j σ k := by
  simp_rw [flag_cons]
  exact weighted_draws h _

end ES

end Subthree
