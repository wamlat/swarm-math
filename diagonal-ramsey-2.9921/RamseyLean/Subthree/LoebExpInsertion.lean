import Subthree.LoebExpGrid

/-! An insertion of distinct coordinate rates gives a nonnegative sum for every nonnegative argument. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {H : J → Ω → ℝ}
  {P : J → ExpSum} {t z : J → ℝ} {s : Finset J}

def inserted (P : J → ExpSum) (s : Finset J) (z : J → ℝ) (j : J) (i : (P j).I) :=
  (P j).c i * (if j ∈ s then (P j).rate i else 1) * exp (-((P j).rate i * z j))

omit [Fintype J] in
lemma inserted_nonneg (hp : ∀ j, (P j).Good) (s : Finset J) (hz : 0 ≤ z) (j : J) :
    0 ≤ ∑ i, inserted P s z j i := by
  by_cases hj : j ∈ s
  · simp only [inserted,ite_eq_left hj]
    exact (hp j _ (hz j)).2
  simp only [inserted,ite_eq_right hj,mul_one]
  exact (hp j _ (hz j)).1.1

lemma inserted_expand (P : J → ExpSum) (s : Finset J) (z : J → ℝ) (r : GridPoint P) :
    (∏ j, inserted P s z j (r j)) =
      massAt P r * rateProd s (rates P r) * decay (rates P r) z := by
  unfold inserted
  rw [prod_mul_distrib,prod_mul_distrib,prod_ite_mem,univ_inter,
    massAt,rateProd,decay,← sum_neg_distrib,exp_sum]
  rfl

theorem inserted_sum (hp : ∀ j, (P j).Good) (s : Finset J) (hz : 0 ≤ z) :
    0 ≤ ∑ r, massAt P r * rateProd s (rates P r) * decay (rates P r) z := by
  simp_rw [← inserted_expand]
  rw [← Fintype.prod_sum (inserted P s z)]
  exact prod_nonneg fun j _ => inserted_nonneg hp s hz j

end Subthree.Frob.Loeb
