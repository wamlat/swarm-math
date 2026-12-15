import Subthree.RunCoveredRows

/-! Remove a weight tending to one and exponentiate the sum of two charge bounds. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Cells
variable {W I J : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b c M : ℝ}

variable {E : Event W} {f g e q : ∀ i, W i → ℝ}

variable {P Q : (∀ i, W i) → Prop}
variable {u v z : ℕ → ℝ} {t : ℝ}
lemma AtMost.remove_weight (h : AtMost v b) (hz : Tendsto z U (𝓝 1))
    (he : ∀ᶠ i in U, z i * u i ≤ v i) : AtMost u b := by
  obtain ⟨y,hy,hs⟩ := h
  have ht := hy.div hz one_ne_zero
  rw [div_one] at ht
  refine ⟨_,ht,?_⟩
  filter_upwards [he,hs,hz.eventually (lt_mem_nhds zero_lt_one)] with i hi hg hp
  exact (le_div_iff₀ hp).mpr ((mul_comm _ _).le.trans (hi.trans hg))

lemma AtMost.price {k : ℕ} (hu : AtMost u (k*a)) (hv : AtMost v (k*b)) (t : ℝ) :
    AtMost (fun i => Real.exp (u i + v i - k*t)) (Real.exp (a+b-t)^k) := by
  have he := ((hu.add hv).add
    (AtMost.of_tendsto (tendsto_const_nhds (x := -((k:ℝ)*t))))).exp
  rw [← Real.exp_nat_mul,mul_sub,mul_add]
  exact he


end Cells

end Subthree.Frob
