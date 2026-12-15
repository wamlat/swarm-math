import Subthree.Mask

/-! Apply the masked estimate to (34.2). The second vector averages
the pivot responses b_v. The mask may depend on the column but it is
fixed when taking the row averages. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset
open Overlaps.Cert (Arm)
variable {V W : Type} [Fintype V] [Fintype W] {μ σ ρ : Weights W} {ν : Weights V}
  {L : W → V → ℝ} {u δ c a b l p r θ : ℝ} {n : ℕ}

def D (σ : Weights W) (L : W → V → ℝ) (y : V) := σ.mean (fun i => L i y)

omit [Fintype V] in
lemma adj_one : adjoint σ L (fun _ => 1) = D σ L := by
  funext y; simp only [adjoint,D,mul_one]

omit [Fintype V] in
lemma adj_bound (ρ : Weights W) {w : W → ℝ} (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hL : ∀ i y, |L i y| ≤ exp l) (y : V) : |adjoint ρ L w y| ≤ exp l := by
  unfold adjoint Weights.mean
  apply (abs_sum_le_sum_abs ..).trans
  conv_rhs => rw [← one_mul (exp l),← ρ.total,sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (ρ.nonneg i),abs_mul,abs_of_nonneg (hw i).1]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (abs_nonneg _) (hw i).2).trans (hL i y)) (ρ.nonneg _)

def masked (ν : Weights V) (L T : W → V → ℝ) (m : V → ℝ) (i j : W) :=
  ν.mean (fun y => m y * (L i y * T j y))

lemma factor (σ ρ : Weights W) (ν : Weights V) (L T : W → V → ℝ) (m : V → ℝ) :
    σ.mean (fun i => ρ.mean (masked ν L T m i)) =
    ν.mean (fun y => m y * (D σ L y * D ρ T y)) := by
  have he (i) : ρ.mean (masked ν L T m i) =
      ν.mean (fun y => m y * (L i y * D ρ T y)) := by
    unfold masked D
    rw [ρ.mean_comm ν (fun j y => m y * (L i y * T j y))]
    simp only [Weights.mean_scale]
  simp_rw [he]
  rw [σ.mean_comm ν (fun i y => m y * (L i y * D ρ T y))]
  simp only [Weights.mean_scale,Weights.mean_right,D]

def err (u δ c a b l : ℝ) :=
  cross (scale u δ c) (logBound u δ a) (logBound u δ b) l +
  cross (scale u δ c) (logBound u δ b) (logBound u δ a) l

theorem deletion (H : Restricted μ ν L u δ c) (ds : Density σ μ a) (dr : Density ρ μ b)
    (hl : 0 ≤ l) (hL : ∀ i y, |L i y| ≤ exp l) {w : W → ℝ} (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    {T : W → V → ℝ} (ht : ∀ i y, (n:ℝ)*T i y = L i y * w i)
    {m : V → ℝ} (hm : ∀ i, m i ∈ Set.Icc (0:ℝ) 1) :
    (n:ℝ) * |σ.mean (fun i => ρ.mean (masked ν L T m i)) -
      ν.mean (fun y => m y*(max (-D σ L y) 0 * max (-D ρ T y) 0))| ≤ err u δ c a b l ∧
    (n:ℝ) * ν.mean (fun y => |D ρ T y|) ≤ 2*(scale u δ c*(logBound u δ b+1)) := by
  have ho (i : W) : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hh := mask (H.upper ds ho) (H.upper dr hw) hl (adj_bound σ ho hL) (adj_bound ρ hw hL) hm
  have ha := absolute (H.upper dr hw)
  have he (y : V) : adjoint ρ L w y = n*D ρ T y := by
    unfold adjoint D
    rw [← Weights.mean_scale]
    simp only [ht]
  have hn := Nat.cast_nonneg (α := ℝ) n
  simp only [adj_one,he,← mul_neg] at hh
  constructor
  · rw [factor,← abs_of_nonneg hn,← abs_mul,mul_sub,← Weights.mean_scale,← Weights.mean_scale]
    apply le_trans _ hh
    apply le_of_eq
    simp only [mul_left_comm (n:ℝ),mul_max_of_nonneg _ _ hn,mul_zero]
  · rw [← Weights.mean_scale]
    simpa only [he,abs_mul,abs_of_nonneg hn] using ha

lemma pivot (A : Arm V p r) (n : ℕ) {i : V} (hi : 0 < A.Δ i)
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    θ*A.Δ i/A.ν.mean (A.H i) ∈ Set.Icc (0:ℝ) 1 ∧
    ∀ y, (n:ℝ)*(θ*(A.H i y/A.ν.mean (A.H i)-1)) =
      Matrix.L A n i y * (θ*A.Δ i/A.ν.mean (A.H i)) := by
  have hp := A.hp.trans (A.lower hi)
  constructor
  · refine ⟨div_nonneg (mul_nonneg hθ.1 hi.le) hp.le,(div_le_one hp).mpr ?_⟩
    apply (mul_le_of_le_one_left hi.le hθ.2).trans
    unfold Arm.Δ Weights.excess
    linarith [A.bp,A.hp]
  intro y
  unfold Matrix.L
  field_simp

end Subthree.Ent

