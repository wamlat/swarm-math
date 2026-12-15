import Subthree.SmallFactors

/-! Embed a weighted kernel in an ordinary rectangular matrix by
multiplying by the square roots of the two weights. Zero weights
require no special choice of a conditional distribution here. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Overlaps Labels Observe

variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {f : W → L → ℝ} {g : V → L → ℝ}
  {n k m : ℕ} {C D τ : ℝ}

def encode (μ : Weights W) (ν : Weights V) (X : W → V → ℝ) : Matrix W V ℝ :=
  Matrix.of fun i j => √(μ.mass i) * √(ν.mass j) * X i j

def rows (μ : Weights W) (f : W → L → ℝ) : Matrix W L ℝ :=
  Matrix.of fun i l => √(μ.mass i) * f i l

lemma encode_sub (μ : Weights W) (ν : Weights V) (X Y : W → V → ℝ) :
    encode μ ν (fun i j => X i j - Y i j) = encode μ ν X - encode μ ν Y := by
  ext i j
  simp only [encode,Matrix.of_apply,Matrix.sub_apply,mul_sub]

lemma encode_inner (μ : Weights W) (ν : Weights V) (X Y : W → V → ℝ) :
    ⟪encode μ ν X,encode μ ν Y⟫ = μ.mean (fun i => ν.mean fun j => X i j * Y i j) := by
  simp only [inner_entries,Weights.mean,mul_sum,encode,Matrix.of_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm,← pow_two,mul_pow,Real.sq_sqrt (μ.nonneg i),
    Real.sq_sqrt (ν.nonneg j),mul_assoc]

lemma encode_norm (μ : Weights W) (ν : Weights V) (X : W → V → ℝ) :
    ‖encode μ ν X‖^2 = Mixed.err μ ν X := by
  rw [← real_inner_self_eq_norm_sq,encode_inner]
  simp only [Mixed.err,pow_two]

lemma row_length (μ : Weights W) (f : W → L → ℝ) :
    ‖rows μ f‖^2 = μ.mean fun i => squareLength (f i) := by
  simp only [norm_square,rows,Matrix.of_apply,mul_pow,Real.sq_sqrt (μ.nonneg _),
    Weights.mean,squareLength,mul_sum]

lemma match_rows (μ : Weights W) (ν : Weights V) (f : W → L → ℝ) (g : V → L → ℝ) :
    encode μ ν (matchesAt f g) = rows μ f * (rows ν g)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,encode,rows,Matrix.of_apply,
    matchesAt,mul_sum]
  exact sum_congr rfl fun l _ => mul_mul_mul_comm _ _ _ _

omit [Fintype L] in
lemma row_gram (μ : Weights W) (f : W → L → ℝ) (n : ℕ) :
    (n:ℝ) • ((rows μ f)ᵀ * rows μ f) = Matrix.of (joint μ n f f) := by
  ext l q
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
    rows,Matrix.of_apply,joint,Weights.mean]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (μ.nonneg i)]

lemma row_gram_error (μ : Weights W) (f : W → L → ℝ) (R : L → L → ℝ) {n : ℕ} (hn : 0 < n) :
    ‖(rows μ f)ᵀ * rows μ f - (n:ℝ)⁻¹ • Matrix.of R‖^2 =
      Mixed.sumSq (fun l q => joint μ n f f l q - R l q) / (n:ℝ)^2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [eq_div_iff (by positivity),mul_comm,← sq_abs (n:ℝ),← Real.norm_eq_abs,← mul_pow,
    ← norm_smul,smul_sub,smul_inv_smul₀ hp.ne',row_gram,norm_square]
  rfl

end Subthree.Frob
