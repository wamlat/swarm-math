import Subthree.SquareAction

/-! Contraction of a quadratic kernel with any bounded Hilbert column yields a bounded function after removing the row weight. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Quad
open Overlaps Tensor

variable {V W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {x y : ∀ i, W i → Vec (I i)}

def Light (μ : ∀ i, Weights (W i)) (a : VectorSpace W) :=
  ∃ c : ℝ, ∀ᶠ i in U, ∀ w, |a.val i w ()| ≤ c * √((μ i).mass w)

lemma Light.function {a : VectorSpace W} (h : Light μ a) :
    ∃ f : Mask W, ∀ᶠ i in U, ∀ w, a.val i w () = √((μ i).mass w) * f.f i w := by
  obtain ⟨c,hc⟩ := h
  let f (i : ℕ) (w : W i) := a.val i w () / √((μ i).mass w)
  have hb : ∀ᶠ i in U, ∀ w, |f i w| ≤ |c| := by
    filter_upwards [hc] with i hi w
    rcases (Real.sqrt_nonneg ((μ i).mass w)).eq_or_lt with he|hp
    · simp [f,← he]
    unfold f
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (hi w).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp.le)
  refine ⟨⟨f,|c|,hb⟩,?_⟩
  filter_upwards [hc] with i hi w
  change _ = _ * (a.val i w () / _)
  rcases (Real.sqrt_nonneg ((μ i).mass w)).eq_or_lt with he|hp
  · have hz := hi w
    rw [← he,mul_zero] at hz
    rw [← he,zero_mul]
    exact abs_nonpos_iff.mp hz
  rw [mul_div_cancel₀ _ hp.ne']

lemma Family.light {ν : ∀ i, Weights (V i)} {z : ∀ i, V i → Vec (I i)}
    (hx : Family μ n x) (hz : Family ν n z) (A : Multiplier W V)
    (he : ∀ i, A.T i = features (μ i) (x i) (x i) * (features (ν i) (z i) (z i))ᵀ)
    (a : VectorSpace V) : Light μ ((A.left ScalarIndex).sectionMap a) := by
  obtain ⟨k,C,h⟩ := hx
  obtain ⟨m,D,g⟩ := hz
  obtain ⟨b,hb⟩ := a.controlled.bound
  refine ⟨D*2*C*b,?_⟩
  filter_upwards [h,g,hb] with i hi gi ha w
  change |(A.T i * a.val i) w ()| ≤ _
  rw [he]
  have hc := zero_le_one.trans hi.one
  have hd := zero_le_one.trans gi.one
  exact (hi.action gi w _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (by positivity)) (Real.sqrt_nonneg _))

end Quad
end Subthree.Frob
