import Subthree.RestrictLists

/-! Degree bounds on the support of a matrix. A product has at
most the product of the two degree bounds, even with cancellations. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

variable {A B : Matrix I J ℝ} {D : Matrix J K ℝ} {d e : ℕ}

def Thin (A : Matrix I J ℝ) (d : ℕ) :=
  ∀ i, ∃ s : Finset J, s.card ≤ d ∧ ∀ j ∉ s, A i j = 0

namespace Thin

omit [Fintype I] [Fintype J] in
lemma of_relation (ha : Thin A d) (h : ∀ i j, A i j = 0 → B i j = 0) : Thin B d := by
  intro i
  obtain ⟨s,hs,ht⟩ := ha i
  exact ⟨s,hs,fun j hj => h i j (ht j hj)⟩

omit [Fintype I] [Fintype J] in
lemma scale (ha : Thin A d) (r : ℝ) : Thin (r • A) d :=
  ha.of_relation fun i j h => by rw [Matrix.smul_apply,h,smul_zero]

omit [Fintype I] [Fintype J] in
lemma plus (ha : Thin A d) (hb : Thin B e) : Thin (A+B) (d+e) := by
  classical
  intro i
  obtain ⟨s,hs,ht⟩ := ha i
  obtain ⟨t,hu,hv⟩ := hb i
  refine ⟨s ∪ t,(card_union_le _ _).trans (Nat.add_le_add hs hu),fun j hj => ?_⟩
  simp only [mem_union,not_or] at hj
  rw [Matrix.add_apply,ht _ hj.1,hv _ hj.2,add_zero]

omit [Fintype I] [Fintype K] in
lemma times (ha : Thin A d) (hb : Thin D e) : Thin (A*D) (d*e) := by
  classical
  choose t ht hz using hb
  intro i
  obtain ⟨s,hs,hu⟩ := ha i
  refine ⟨s.biUnion t,(card_biUnion_le_card_mul _ _ e (fun j _ => ht j)).trans
    (Nat.mul_le_mul_right _ hs),fun k hk => ?_⟩
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ s
  · rw [hz j k (fun h => hk (mem_biUnion.mpr ⟨j,hj,h⟩)),mul_zero]
  rw [hu j hj,zero_mul]

omit [Fintype I] in
lemma identity [DecidableEq I] : Thin (1 : Matrix I I ℝ) 1 := by
  refine fun i => ⟨{i},by simp,fun j hj => ?_⟩
  simp [Ne.symm (notMem_singleton.mp hj)]

end Thin
end Padded
end Subthree.Frob
