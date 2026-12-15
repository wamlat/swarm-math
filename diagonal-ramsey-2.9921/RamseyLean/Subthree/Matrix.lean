import Subthree.Stationary
import Reduction

/-! Construct the finite weighted columns of §4 from an arm of an actual
maximizer. The indices for rows are arbitrary, so restriction does not
affect the column centering or the estimates. -/
noncomputable section
namespace Subthree
open Overlaps Real Finset
open Overlaps.Cert (Arm)
namespace Matrix

variable {V : Type} [Fintype V] {p r : ℝ} (A : Arm V p r) (n : ℕ)

def den := p+2*A.β
def scale := n*den A/A.β
def L (i y : V) := ((n:ℝ)/A.Δ i)*(A.H i y-A.ν.mean (A.H i))

lemma dpos : 0 < den A := by unfold den; linarith [A.bp,A.hp]
lemma positive (hn : 0 < n) : 0 < scale A n :=
  div_pos (mul_pos (Nat.cast_pos.mpr hn) (dpos A)) A.bp

lemma centred (i : V) : A.ν.mean (L A n i) = 0 := by
  unfold L
  rw [Weights.mean_scale, Weights.mean_sub, Weights.mean_const, sub_self,mul_zero]

lemma density_bound {μ : Weights V} (hl : ∀ i, 0 < μ.mass i → 0 < A.Δ i)
    (hr : μ.mean A.ratio = 1) : den A ≤ 1 := by
  by_contra! hbig
  have h : μ.mean (fun _ => 1) < μ.mean A.ratio := by
    have he : ∃ i, 0 < μ.mass i := by
      by_contra! hn
      have h' := sum_nonpos (s := univ) fun i _ => hn i
      rw [μ.total] at h'
      norm_num at h'
    have aux (i : V) (hi : 0 < μ.mass i) : μ.mass i*1 < μ.mass i*A.ratio i := by
      apply mul_lt_mul_of_pos_left _ hi
      rw [Arm.ratio,lt_div_iff₀ (hl i hi)]
      unfold Arm.Δ Weights.excess
      unfold den at hbig
      linarith only [hbig,A.mean_le A.ν i]
    obtain ⟨i,hi⟩ := he
    apply sum_lt_sum _ ⟨i,mem_univ _,aux i hi⟩
    intro j _
    rcases (μ.nonneg j).eq_or_lt with hj|hj
    · simp [← hj]
    · exact (aux j hj).le
  rw [Weights.mean_const,hr] at h
  exact lt_irrefl _ h

lemma pointwise {i : V} (hi : 0 < A.Δ i) (hn : 0 < n) (y : V) :
    L A n i y / scale A n - (A.H i y / den A - 1) =
      (A.ratio i-1)*(A.H i y-p-A.β)/den A := by
  have hd := dpos A
  have hb := A.bp
  have he : A.ν.mean (A.H i) = A.Δ i + p + A.β := by unfold Arm.Δ Weights.excess; ring
  unfold L scale Arm.ratio
  rw [he]
  field_simp
  unfold den
  ring

lemma uniform_error {t : ℝ} {i : V} (hi : 0 < A.Δ i) (hn : 0 < n)
    (ht : |A.ratio i-1| ≤ t) (y : V) :
    |L A n i y / scale A n - (A.H i y / den A - 1)| ≤ t / den A := by
  rw [pointwise A n hi hn,abs_div,abs_of_pos (dpos A),abs_mul]
  apply div_le_div_of_nonneg_right _ (dpos A).le
  apply (mul_le_of_le_one_right (abs_nonneg _) _).trans ht
  unfold Arm.Δ Weights.excess at hi
  rw [abs_le]
  constructor <;> linarith [A.mean_le A.ν i,(A.bounded i y).1,(A.bounded i y).2,A.hp,A.bp]

lemma bounded {i : V} (hi : 0 < A.Δ i) {t : ℝ} (ht : |A.ratio i-1| ≤ t) (y : V) :
    |L A n i y| ≤ n*(1+t)/A.β := by
  have hg : 0 ≤ A.ν.mean (A.H i) := A.ν.mean_nonneg (fun j => (A.bounded i j).1)
  have h1 : |A.H i y-A.ν.mean (A.H i)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(A.bounded i y).1,(A.bounded i y).2,A.mean_le A.ν i]
  rw [L,abs_mul,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hi.le)]
  apply (mul_le_of_le_one_right (by positivity) h1).trans
  have h2 := (abs_le.mp ht).2
  unfold Arm.ratio at h2
  rw [div_le_div_iff₀ hi A.bp]
  have h3 := (div_le_iff₀ hi).mp (show A.β/A.Δ i ≤ t+1 by linarith)
  linarith only [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)]

def column {m : ℕ} (f : Fin m → V) (hn : 0 < n) : Ramsey.Column m where
  m := Fintype.card V
  weight y := A.ν.mass ((Fintype.equivFin V).symm y)
  mass := ((Fintype.equivFin V).symm.sum_comp A.ν.mass).trans A.ν.total
  nonneg _ := A.ν.nonneg _
  L i y := L A n (f i) ((Fintype.equivFin V).symm y)
  centred i := ((Fintype.equivFin V).symm.sum_comp
    (fun y => A.ν.mass y * L A n (f i) y)).trans (centred A n (f i))
  scale := scale A n
  positive := positive A n hn

theorem overlap {m : ℕ} (f : Fin m → V) (hn : 0 < n) (i j : Fin m) :
    (column A n f hn).overlap univ i j =
      (∑ y, A.ν.mass y * L A n (f i) y * L A n (f j) y) / scale A n := by
  exact congrArg (fun z => z / scale A n) ((Fintype.equivFin V).symm.sum_comp
    (fun y => A.ν.mass y * L A n (f i) y * L A n (f j) y))

end Matrix
end Subthree
