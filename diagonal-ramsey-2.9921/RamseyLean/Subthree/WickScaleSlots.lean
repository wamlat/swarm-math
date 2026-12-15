import Subthree.WickScalarSeries

/-! Wick homogeneity with one factor of the scale for each singleton and two for each pair. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Wick
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B D K I J S T : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype K]
  [Fintype I] [Fintype J] [Fintype S] [Fintype T] [DecidableEq A] [DecidableEq B]
  [DecidableEq D] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {c d : A → A → ℝ}

omit [DecidableEq A] in
lemma weight_scale (r : ℝ) (c : A → A → ℝ) (m : Matching A) :
    weight (fun a b => r^2*c a b) m = r^(Fintype.card A) * weight c m := by
  rw [weight,weight,prod_mul_distrib,prod_const,card_univ,← pow_mul,← even m]

lemma paired_scale (r : ℝ) (c : A → A → ℝ) :
    paired (fun a b => r^2*c a b) = r^(Fintype.card A) * paired c := by
  simp only [paired,weight_scale,mul_sum]

lemma piece_scale (r : ℝ) (x : A → ℝ) (c : A → A → ℝ) (t : A → Bool) :
    piece (fun a => r*x a) (fun a b => r^2*c a b) t = r^(Fintype.card A) * piece x c t := by
  have he := Fintype.card_congr (marked t)
  rw [Fintype.card_sum] at he
  rw [piece,piece,prod_mul_distrib,prod_const,card_univ,← he,pow_add]
  unfold restricted
  rw [paired_scale]
  ring

theorem shifted_scale (r : ℝ) (x : A → ℝ) (c : A → A → ℝ) :
    shifted (fun a => r*x a) (fun a b => r^2*c a b) = r^(Fintype.card A) * shifted x c := by
  simp only [shifted,piece_scale,mul_sum]

end Chaos

end Subthree.Frob.Residual.Retain
