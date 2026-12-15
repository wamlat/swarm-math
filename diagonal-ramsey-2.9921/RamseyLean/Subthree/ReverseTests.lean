import Subthree.SwapMomentSides

/-! Small retention at either scale is independent of the orientation of a split. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Retain
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

  {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]

lemma Budget.right {Y : Test J K} (h : Budget n Y) (X : Test I J) : Budget n (X.comp Y) := by
  obtain ⟨b,hb,hx⟩ := h
  refine ⟨b,hb,?_⟩
  filter_upwards [X.bound,hx] with i hi hq
  exact (pow_le_pow_left₀ (norm_nonneg _)
    ((hi (Y.val i)).trans_eq (one_mul _)) 2).trans hq

lemma Thin.mono {X : Test I J} {u v : ℕ} (h : Thin n u X)
    (hn : Tendsto n U atTop) (hu : u ≤ v) : Thin n v X := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ h
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
  have hv : 1 ≤ (n i:ℝ) := by exact_mod_cast hi
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (pow_le_pow_right₀ hv hu)

def Sparse (n : ℕ → ℕ) (g : B ⊕ C ≃ A) (z : Seq (Slots A I)) :=
  ∀ {J : ℕ → Type} [∀ i, Fintype (J i)] (X : Test (Arr C I) J), Budget n X →
    Tendsto (fun i => ‖mat g z i * X.val i‖) U (𝓝 0)

variable {g : B ⊕ C ≃ A} {z : Seq (Slots A I)} {r : ℕ}

lemma Light.sparse (h : Light n r g z) (hn : Tendsto n U atTop)
    (hr : 2 ≤ r) : Sparse n g z :=
  fun X hx => h X ((hx.thin hn).mono hn hr)

lemma Light.turn (h : Light n r g z) : Light n r (reverse g) z := by
  intro J _ X hx
  obtain ⟨P,hp⟩ := on_left (mat g z) X
  exact (h _ (hx.right P)).congr' (Eventually.of_forall fun i => by
    dsimp only
    rw [reverse_mat, hp])

lemma Sparse.turn (h : Sparse n g z) : Sparse n (reverse g) z := by
  intro J _ X hx
  obtain ⟨P,hp⟩ := on_left (mat g z) X
  exact (h _ (hx.right P)).congr' (Eventually.of_forall fun i => by
    dsimp only
    rw [reverse_mat, hp])

end Retain

end Residual

end Subthree.Frob
