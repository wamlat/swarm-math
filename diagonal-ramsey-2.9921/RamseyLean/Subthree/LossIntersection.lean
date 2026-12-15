import Subthree.RunRootPairing

/-! The largest scaled column intersection over all permitted pairs of matches, with zero included for the empty case. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {f g : W → I → ℝ} {L : W → V → ℝ}
  {a : I → Finset V} {n k m r : ℕ} {C D B b δ η d H : ℝ}
  {G : I → I → Prop} {u : V → I → ℝ} {w : W × W}

def sharedMass (ν : Weights V) (a : I → Finset V) (n : ℕ) (l q : I) :=
  (n:ℝ) * ES.mass ν (a l ∩ a q)

def jointPairs (G : I → I → Prop) (T : Finset I) :=
  (T ×ˢ T).filter (fun t => G t.1 t.2)

def overlapSet (ν : Weights V) (a : I → Finset V) (n : ℕ) (G : I → I → Prop) (T : Finset I) :=
  insert (0:ℝ) ((jointPairs G T).image fun t => sharedMass ν a n t.1 t.2)

def collision (ν : Weights V) (a : I → Finset V) (n : ℕ) (G : I → I → Prop) (T : Finset I) :=
  (overlapSet ν a n G T).max' (insert_nonempty _ _)

omit [Fintype I] in
lemma collision_nn (ν : Weights V) (a : I → Finset V) (n : ℕ) (G : I → I → Prop)
    (T : Finset I) : 0 ≤ collision ν a n G T :=
  le_max' _ _ (mem_insert_self _ _)

omit [Fintype I] in
lemma sharedMass_le (ν : Weights V) (a : I → Finset V) (n : ℕ)
    {T : Finset I} {l q : I} (hl : l ∈ T) (hq : q ∈ T) (hg : G l q) :
    sharedMass ν a n l q ≤ collision ν a n G T :=
  le_max' (overlapSet ν a n G T) (sharedMass ν a n l q) (mem_insert_of_mem (mem_image.mpr
    ⟨(l,q),mem_filter.mpr ⟨mem_product.mpr ⟨hl,hq⟩,hg⟩,rfl⟩))

omit [Fintype I] in
lemma collision_le {T : Finset I} (hh : 0 ≤ H)
    (h : ∀ l ∈ T, ∀ q ∈ T, G l q → sharedMass ν a n l q ≤ H) :
    collision ν a n G T ≤ H := by
  apply max'_le
  intro v hv
  rcases mem_insert.mp hv with rfl|hw
  · exact hh
  obtain ⟨⟨l,q⟩,hf,rfl⟩ := mem_image.mp hw
  obtain ⟨ht,hg⟩ := mem_filter.mp hf
  exact h l (mem_product.mp ht).1 q (mem_product.mp ht).2 hg

end Subthree.Labels
