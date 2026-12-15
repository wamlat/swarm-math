import Subthree.MixerSupport

/-! Right multiplication by an algebra element is an exact linear
combination of two list generators at all large indices. -/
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

variable {A : Generator W J n} {D : Multiplier J J}

lemma mixed (ha : A ∈ family μ J n) {X : ∀ i, Mats J J i} {d : ℕ}
    (h : ∀ᶠ i in U, Mixer (X i) d) :
    ∃ B ∈ family μ J n, ∀ i, B.T i = A.T i * X i := by
  obtain ⟨k,C,hk⟩ := ha
  have he : ∀ᶠ i in U, Form (μ i) (A.T i * X i) (n i) (k*(d+1)) (cost d C) :=
    (hk.and h).mono fun _ hi => hi.1.action hi.2
  obtain ⟨B,hb,hB⟩ := realize he
  exact ⟨B,hb,congrFun hB⟩

theorem action (ha : A ∈ family μ J n) (hd : D.T ∈ (algebra J).carrier) :
    ∃ B ∈ family μ J n, ∃ F ∈ family μ J n, ∃ r : ℝ,
      ∀ᶠ i in U, A.T i * D.T i = r • (B.T i - F.T i) := by
  obtain ⟨d,c,hc,h⟩ := hd
  have hx := h.mono fun i hi => split_mixer hc hi.1 hi.2.1 hi.2.2
  obtain ⟨X,hX⟩ := witnesses hx
  obtain ⟨Y,hY⟩ := witnesses hX
  obtain ⟨B,hb,hB⟩ := mixed ha (hY.mono fun _ hi => hi.1)
  obtain ⟨F,hf,hF⟩ := mixed ha (hY.mono fun _ hi => hi.2.1)
  refine ⟨B,hb,F,hf,scale d c,?_⟩
  filter_upwards [hY] with i hi
  rw [hB,hF,hi.2.2,Matrix.mul_smul,Matrix.mul_sub]

end Padded
end Subthree.Frob
