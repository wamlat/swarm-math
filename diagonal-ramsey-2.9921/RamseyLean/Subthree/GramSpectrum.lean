import Subthree.SpectralIntertwine

/-! Row and coefficient coordinates of the two positive matrices
associated to a rectangular factor. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [DecidableEq J]

variable [DecidableEq I]

omit [DecidableEq I] in
lemma scaled_basis (T : Matrix I J ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (q : Axes J) (e : J → ℝ), q.mat e = t • (Tᵀ*T) ∧ ∀ i, 0 ≤ e i := by
  obtain ⟨Q,d,hq,hd,hp⟩ := gram_basis T
  rw [Orth.rotate_gram] at hd
  let q : Axes J := ⟨Q,hq⟩
  refine ⟨q,fun i => t * d i,?_,fun i => mul_nonneg ht (hp i)⟩
  rw [q.smul,q.expand hd]

structure Spectrum (T : Matrix I J ℝ) (t : ℝ) where
  p : Axes I
  q : Axes J
  d : I → ℝ
  e : J → ℝ
  row : p.mat d = t • (T*Tᵀ)
  col : q.mat e = t • (Tᵀ*T)
  dn : ∀ i, 0 ≤ d i
  en : ∀ j, 0 ≤ e j

theorem spectrum (T : Matrix I J ℝ) {t : ℝ} (ht : 0 ≤ t) : Nonempty (Spectrum T t) := by
  obtain ⟨q,e,hq,he⟩ := scaled_basis T ht
  obtain ⟨p,d,hp,hd⟩ := scaled_basis Tᵀ ht
  rw [Matrix.transpose_transpose] at hp
  exact ⟨p,q,d,e,hp,hq,hd,he⟩

namespace Spectrum
variable {T : Matrix I J ℝ} {t : ℝ} (s : Spectrum T t)

lemma commute (f : ℝ → ℝ) :
    s.p.mat (fun i => f (s.d i)) * T = T * s.q.mat (fun i => f (s.e i)) := by
  apply s.p.intertwine s.q _ f
  rw [s.row,s.col,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]

lemma transfer (f : ℝ → ℝ) :
    s.p.mat (fun i => f (s.d i) * s.d i) =
      t • (T * s.q.mat (fun i => f (s.e i)) * Tᵀ) := by
  rw [s.p.mul,s.row,← s.commute f,Matrix.mul_smul,Matrix.mul_assoc]

lemma row_sandwich (u : I → ℝ) :
    t • ((s.p.mat u*T)*(s.p.mat u*T)ᵀ) =
      s.p.mat (fun i => (u i)^2 * s.d i) := by
  rw [Matrix.transpose_mul,s.p.symm,Matrix.mul_assoc,← Matrix.mul_assoc T,
    ← Matrix.mul_smul,← Matrix.smul_mul,← s.row,← s.p.mul,← s.p.mul]
  congr 1
  exact funext fun _ => by ring

lemma col_sandwich (u : J → ℝ) :
    t • ((T*s.q.mat u)ᵀ*(T*s.q.mat u)) =
      s.q.mat (fun i => (u i)^2 * s.e i) := by
  rw [Matrix.transpose_mul,s.q.symm,Matrix.mul_assoc,← Matrix.mul_assoc Tᵀ,
    ← Matrix.mul_smul,← Matrix.smul_mul,← s.col,← s.q.mul,← s.q.mul]
  congr 1
  exact funext fun _ => by ring

end Spectrum
end Subthree.Frob
