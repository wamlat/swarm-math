import Subthree.CliquePatternSum

/-! Weighted open degrees and the exact correction for a missing edge at the sampled vertex. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace ES
variable {V : Type} [Fintype V] [DecidableEq V]
  {C : Colour V} {W Q S Y Z : Finset V} {μ : Weights V}
  {N k : ℕ} {j : Bool} {p a b c d t δ ε : ℝ}

def mass (μ : Weights V) (W : Finset V) := ∑ x ∈ W, μ.mass x

omit [DecidableEq V] in
lemma mass_nn (μ : Weights V) (W : Finset V) : 0 ≤ mass μ W :=
  sum_nonneg fun x _ => μ.nonneg x

omit [DecidableEq V] in
lemma mass_mono (μ : Weights V) (h : W ⊆ S) : mass μ W ≤ mass μ S :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => μ.nonneg x

omit [DecidableEq V] in
lemma mass_univ (μ : Weights V) : mass μ univ = 1 := μ.total

omit [DecidableEq V] in
lemma mass_le (μ : Weights V) (W : Finset V) : mass μ W ≤ 1 :=
  (mass_mono μ (subset_univ _)).trans_eq (mass_univ μ)

lemma mass_mean (μ : Weights V) (W : Finset V) :
    mass μ W = μ.mean (fun x => if x ∈ W then 1 else 0) := by
  simp [mass,Weights.mean,mul_ite]

def degree (C : Colour V) (j : Bool) (μ : Weights V) (v : V) :=
  μ.mean fun x => if C.Adj j x v then 1 else 0

lemma degree_cut (C : Colour V) (j : Bool) (μ : Weights V) (v : V) :
    degree C j μ v = mass μ (C.cut univ j v) := by
  rw [mass_mean]
  simp [degree,Colour.cut]

lemma missing_mass (C : Colour V) (μ : Weights V) (v : V) :
    μ.mean (fun x => if ¬ C.Adj false x v then 1 else 0) = degree C true μ v + μ.mass v := by
  have he : μ.mass v = μ.mean fun x => if v = x then 1 else 0 := by
    simp [Weights.mean,mul_ite]
  rw [he,degree,← Weights.mean_add]
  congr 1
  funext x
  by_cases hx : x = v
  · simp [hx,Colour.Adj]
  rcases Bool.eq_false_or_eq_true (C.edge x v) with he|he <;> simp [Colour.Adj,hx,Ne.symm hx,he]

end ES

end Subthree
