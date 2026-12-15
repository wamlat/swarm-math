import Subthree.PaddedForm

/-! The family of all padded list generators with fixed row laws
and a specified common ambient space. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
open Overlaps Labels Observe
namespace Padded
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (J i)] {μ : ∀ i, Weights (W i)}

def family (μ : ∀ i, Weights (W i)) (J : ℕ → Type) [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] (n : ℕ → ℕ) : Set (Generator W J n) :=
  {A | ∃ (k : ℕ) (C : ℝ), ∀ᶠ i in U, Form (μ i) (A.T i) (n i) k C}

lemma realize {T : ∀ i, Mats W J i} {k : ℕ} {C : ℝ}
    (h : ∀ᶠ i in U, Form (μ i) (T i) (n i) k C) :
    ∃ A ∈ family μ J n, A.T = T := by
  let c := √(k:ℝ) + √(massBound k C)
  have ha : ∀ᶠ i in U, ‖T i‖ ≤ c * √(n i:ℝ) :=
    h.mono fun _ hi => hi.length.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hb : ∀ᶠ i in U, ‖gram T i‖ ≤ c :=
    h.mono fun _ hi => hi.gram.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  exact ⟨⟨T,c,by unfold c; positivity,ha,hb⟩,⟨k,C,h⟩,rfl⟩

lemma member (R : Lists W J n) : R.generator ∈ family R.μ J n := by
  refine ⟨R.k,R.C,R.valid.mono fun i hi => ⟨J i,inferInstance,Function.Embedding.refl _,
    R.f i,hi,?_⟩⟩
  have he : slot (Function.Embedding.refl (J i)) = 1 := by
    ext a b
    simp [slot,Matrix.one_apply]
  rw [he,Matrix.mul_one]
  rfl

theorem supported (hn : Tendsto n U atTop) {A : Generator W J n} (h : A ∈ family μ J n) :
    Nonempty (Support A) := by
  obtain ⟨k,C,hk⟩ := h
  obtain ⟨P,hP⟩ := witnesses (hk.mono fun _ hi => hi.support)
  exact ⟨hn,√(k:ℝ),P,hP⟩

end Padded
end Subthree.Frob
