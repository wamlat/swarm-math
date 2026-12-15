import Subthree.GraphAllOrders

/-! Column products along a list of independent row pivots. -/
noncomputable section
namespace Subthree.Weighted
open Overlaps Real Filter Finset Ent Observe Frob.Coupling
open scoped Topology
namespace Pivot
variable {W V U : Type} [Fintype W] [Fintype V] [Fintype U]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {n r u δ c t D a b : ℝ} {k : ℕ} {w : V → ℝ}

def bump (L : W → V → ℝ) (r t : ℝ) (i : W) (y : V) := t/r * L i y

def tilt (L : W → V → ℝ) (r t : ℝ) (x : Fin k → W) (y : V) :=
  ∏ j, (1 + bump L r t (x j) y)

omit [Fintype W] [Fintype V] in
lemma tilt_cons (L : W → V → ℝ) (r t : ℝ) (x : Fin k → W) (v : W) (y : V) :
    tilt L r t (Observe.cons v x) y = tilt L r t x y + tilt L r t x y * bump L r t v y := by
  rw [tilt,prod_cons (fun i => 1 + bump L r t i y),mul_add,mul_one]
  rfl

lemma bump_le (h : Input μ ν L n r u δ c) (ht : |t| ≤ c/4) (v : W) (y : V) :
    |bump L r t v y| ≤ 1/2 := by
  have hc := h.tests.param
  have hr := h.power.trans_le h.low
  rw [bump,abs_mul,abs_div,abs_of_pos hr]
  apply (mul_le_mul (div_le_div_of_nonneg_right ht hr.le) (h.size v y)
    (abs_nonneg _) (by positivity)).trans
  field_simp
  linarith only [h.low]

lemma tilt_bounds (h : Input μ ν L n r u δ c) (ht : |t| ≤ c/4)
    (x : Fin k → W) (y : V) :
    (1/2:ℝ)^k ≤ tilt L r t x y ∧ tilt L r t x y ≤ 2^k := by
  have hlo (j : Fin k) : 1/2 ≤ 1 + bump L r t (x j) y := by
    linarith only [(abs_le.mp (bump_le h ht (x j) y)).1]
  have hhi (j : Fin k) : 1 + bump L r t (x j) y ≤ 2 := by
    linarith only [(abs_le.mp (bump_le h ht (x j) y)).2]
  constructor
  · simpa only [tilt,prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (f := fun _ : Fin k => (1/2:ℝ))
        (fun _ _ => by norm_num) (fun i _ => hlo i)
  simpa only [tilt,prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s := univ) (fun i _ => (by norm_num : (0:ℝ) ≤ 1/2).trans (hlo i))
      (fun i _ => hhi i)

end Pivot
end Subthree.Weighted

