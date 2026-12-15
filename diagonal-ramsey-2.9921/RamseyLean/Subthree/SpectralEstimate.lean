import Subthree.CappedInverse

/-! Squared Frobenius error of the capped inverse in terms of the
trace norm of the perturbation. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma Op.sub {A B : Matrix I J ℝ} {a b : ℝ} (ha : Op A a) (hb : Op B b) :
    Op (A-B) (a+b) := by
  intro _ _ X
  rw [Matrix.sub_mul,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ha X) (hb X))

variable [DecidableEq J]
namespace Axes
variable (q r : Axes J)

def capped (δ : ℝ) (d : J → ℝ) := q.mat (fun i => capInv δ (d i))

lemma capped_op {δ : ℝ} (hδ : 0 < δ) (d : J → ℝ) :
    Op (q.capped δ d) (1/δ) :=
  q.operator (by positivity) (fun _ => cap_bound hδ _)

theorem capped_error {δ : ℝ} (hδ : 0 < δ) (d e : J → ℝ) :
    ‖q.capped δ d - r.capped δ e‖^2 ≤
      2*(1/δ)^3 * nuclear (q.mat d - r.mat e) := by
  have hb : Op (r.capped δ e - q.capped δ d) (1/δ+1/δ) :=
    Op.sub (r.capped_op hδ e) (q.capped_op hδ d)
  have he := (nuclear_dual (q.mat d-r.mat e)).2 _ (by positivity : 0 ≤ 1/δ+1/δ) _ hb
  apply (q.compare r d e _ _ (fun _ _ => cap_compare hδ _ _)).trans
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) (sq_nonneg _)).trans_eq (by ring)

lemma poly_power (d : J → ℝ) (k : ℕ) :
    q.mat (fun i => (d i)^k) = q.mat d ^ k := by
  induction k with
  | zero => simp only [pow_zero,q.one]
  | succ k ih =>
    simp only [pow_succ,← ih,q.mul]

lemma poly_error {d : J → ℝ} {p : Polynomial ℝ} {f : ℝ → ℝ} {c ε : ℝ}
    (hc : 0 ≤ c) (he : 0 ≤ ε) (hd : Op (q.mat d) c)
    (hp : ∀ x ∈ Set.Icc (-c) c, |p.eval x - f x| < ε) :
    Op (q.mat (fun i => p.eval (d i)) - q.mat (fun i => f (d i))) ε := by
  rw [← q.sub]
  exact q.operator he (fun i => (hp _ (abs_le.mp (q.entries hc hd i))).le)

end Axes
end Subthree.Frob
