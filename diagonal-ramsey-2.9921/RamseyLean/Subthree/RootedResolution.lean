import Subthree.RootedFirstFactor

/-! Resolution of a tensor moment by separate cell averages on the two parts of the slots. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable (e : B ⊕ C ≃ A)

variable {l : ∀ i, W i → Vec (B → I i)} {r : ∀ i, W i → Vec (C → I i)}
  (h : HasMoments μ l) (g : HasMoments μ r)

def resolves (m : Space (Slots A I)) (μ : ∀ i, Weights (W i))
    (l : ∀ i, W i → Vec (B → I i)) (r : ∀ i, W i → Vec (C → I i)) :=
  ∀ (z : Seq (Slots B I)) (t : Seq (Slots C I)),
    Tendsto (fun i => (μ i).mean fun w => ⟪z.val i,l i w⟫ * ⟪t.val i,r i w⟫)
      U (𝓝 ⟪image (combine e z t),m⟫)

def term (P : Level W) :=
  joint (uniformSplit e I) (P.law μ) (fun a => prim B I (P.value h a)) (P.value g)

lemma term_eq (P : Level W) :
    term e h g P = proj e (prediction (uniformSplit e I) h g P) := by
  simp only [term,prediction,joint,map_sum,map_smul,proj_join]

theorem resolution {m : Space (Slots A I)} (hm : resolves e m μ l r) :
    Tendsto (term e h g) atTop (𝓝 (proj e m)) := by
  obtain ⟨v,hv⟩ := converges (uniformSplit e I) h g
  have he : proj e v = proj e m := by
    apply projection_equal
    intro z t _
    have ht := recovered (uniformSplit e I) h g z t (hm z t)
    rw [join_image] at ht
    rw [real_inner_comm,real_inner_comm _ m]
    exact tendsto_nhds_unique (tendsto_const_nhds.inner hv) ht
  rw [← he]
  simp only [funext (term_eq e h g)]
  exact ((proj e).continuous.tendsto v).comp hv

end Subthree.Frob.Tensor.Rooted
