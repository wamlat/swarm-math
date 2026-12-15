import Subthree.ClusterDominated

/-! Forbid every pair of copies whose original positions were forbidden. The cubic bound and separation persist. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

def pullPairs (A : Type) (G : L → L → Prop) (s t : L × A) := G s.1 t.1

lemma holes_pull (A : Type) [Fintype A] (G : L → L → Prop) :
    holes (pullPairs A G) = (Fintype.card A:ℝ)^2 * holes G := by
  let f (l q : L) := if G l q then (0:ℝ) else 1
  have he (x y : L × A) : (if pullPairs A G x y then (0:ℝ) else 1) = f x.1 y.1 := by
    by_cases h : G x.1 y.1 <;> simp [pullPairs,h,f]
  change _ = _ * ∑ l, ∑ q, f l q
  simp only [holes,he,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,sq,mul_assoc]

omit [Fintype L] [Fintype A] in
lemma permits.pull {G : L → L → Prop} (h : permits μ u n G)
    {b : W → L × A → ℝ} (hb : ∀ x l, 0 ≤ b x l ∧ b x l ≤ u x l.1) :
    permits μ b n (pullPairs A G) := by
  intro l q hl
  apply lt_of_le_of_lt _ (h l.1 q.1 hl)
  exact μ.mean_mono fun x => mul_le_mul (hb x l).2 (hb x q).2 (hb x q).1
    ((hb x l).1.trans (hb x l).2)

end Subthree.Labels
