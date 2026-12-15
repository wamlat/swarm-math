import Subthree.WickMomentLimit

/-! The even-order coefficient is the Gaussian moment count and is bounded by the order of the variance moment raised to itself. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}
variable {I W : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (W i)]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {h : HasMoments μ x}
  {v z : Seq (Slots Bool I)} {M c : ℝ}
open Cells

open Cells.Level
variable {p : ℕ → Level W} {b : ℝ}

def coeff (s : ℕ) := Fintype.card (Matching (Fin (2*s)))

theorem coeff_eq (s : ℕ) : coeff s * (s.factorial * 2^s) = (2*s).factorial :=
  card (A := Fin (2*s)) (Fintype.card_fin _)

lemma coeff_zero : coeff 0 = 1 := by simpa using coeff_eq 0

lemma coeff_le (s : ℕ) : coeff s ≤ s^s := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < s.factorial * 2^s)
  rw [coeff_eq]
  apply (Nat.factorial_two_mul_le s).trans_eq
  rw [mul_pow]
  ring

theorem even_limit (s : ℕ) (hd : Diffuse μ x) (hp : Gaussian h p) :
    Tendsto (fun l => (coeff s : ℝ) *
      ((p l).law μ).avg (fun a d => (variance h (p l) a d)^s))
      atTop (𝓝 (gramLimit μ x (2*s))) := by
  rcases Nat.eq_zero_or_pos s with hs|hs
  · subst s
    have hg : gramLimit μ x 0 = 1 := by
      apply limit_eq
      simp only [gramMoment,pow_zero,Weights.avg_const]
      exact tendsto_const_nhds
    simp only [coeff_zero,Nat.cast_one,pow_zero,Weights.avg_const,one_mul,mul_zero,hg]
    exact tendsto_const_nhds
  have := (show NeZero (2*s) from ⟨by omega⟩)
  have he := moment_limit (Fin (2*s)) hd hp
  simp only [Fintype.card_fin,show 2*s/2 = s by omega] at he
  exact he


end Wick

end Subthree.Frob
