import Subthree.RoundedError

/-! Indicator-valued threshold lists and their averages. The
averages retain the original uniform generator bounds. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
open Overlaps Labels Observe Padded
namespace Lists
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (L i)]

variable (R : Lists W L n)

def Binary := ∀ i w l, R.f i w l = 0 ∨ R.f i w l = 1

def threshold (m : ℕ) (j : Fin (m+1)) : Lists W L n where
  μ := R.μ
  f i w l := Padded.bit m j (R.f i w l)
  k := (m+1) * R.k
  C := ((m+1:ℕ):ℝ)*R.C
  valid := R.valid.mono fun _ hi => bit_family hi m j

omit [∀ i, DecidableEq (L i)] in
lemma binary (m : ℕ) (j : Fin (m+1)) : (R.threshold m j).Binary :=
  fun _ _ _ => bit_values _ _ _

def average (m : ℕ) : Lists W L n where
  μ := R.μ
  f i w l := rounded m (R.f i w l)
  k := R.k
  C := R.C
  valid := R.valid.mono fun _ hi => rounded_family hi m

omit [∀ i, DecidableEq (L i)] in
lemma average_matrix (m i : ℕ) :
    (R.average m).matrix i =
      allowance m • ∑ j, (R.threshold m j).matrix i := by
  ext w l
  simp only [average,threshold,matrix,rows,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.sum_apply,rounded,mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma average_pair_bound (S : Lists V L n) (m : ℕ) :
    ‖image ((R.average m).counts (S.average m))‖ ≤ √(R.generator.C*S.generator.C) :=
  (R.average m).generator.pair_bound (S.average m).generator

end Lists
end Subthree.Frob
