import Subthree.TrimmedPairing

/-! Pairing with a moment tensor vanishes under the internal rank tests on the form and the singleton tests on the moment. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Trim
open Retain Slots
open scoped Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

  {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]

variable [∀ i, Nonempty (I i)] {S T : Finset A} {z y m : Seq (Tensor.Slots A I)}
  {H₀ ξ τ : ℝ}

variable {p : A} {F : ℕ → ℝ} {C₀ : ℝ}

def MomentRows (n : ℕ → ℕ) (m : Seq (Tensor.Slots A I))
    (μ : ∀ i, Weights (W i)) (p : A) (a c C₀ : ℝ) (F : ℕ → ℝ) :=
  ∀ᶠ i in U, ∃ X : A → W i → Vec (I i),
    Rows (μ i) X p (n i) a c C₀ F ∧ m.val i = averageWord (μ i) X

lemma MomentRows.vanishing (h : MomentRows n m μ p a c C₀ F)
    (hn : Tendsto n U atTop) (ha : 4 ≤ Fintype.card A) : Vanishing n m := by
  intro b hb δ hd
  obtain ⟨τ,N₀,ht,_,he⟩ := form_estimate p ha a c C₀ F hb hd
  have hu : Tendsto (fun i => (n i:ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hn
  refine ⟨τ,ht,?_⟩
  filter_upwards [hu.eventually (eventually_ge_atTop N₀),h] with i hi hw y hy
  obtain ⟨X,hx,hm⟩ := hw
  rw [hm]
  exact he _ hi hx hy

theorem moment_pairing (hn : Tendsto n U atTop) (ha : 4 ≤ Fintype.card A)
    (h : MomentRows n m μ p a c C₀ F) (hr : Ranks n z m) : ⟪image z,image m⟫ = 0 :=
  hr.vanish hn (h.vanishing hn ha)

end Trim

end Residual

end Subthree.Frob
