import Subthree.IndicatorEquivalence

/-! A term is a binary count minus its conditional prediction on the same
partition of both copies of the row space. -/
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

variable [∀ i, DecidableEq (W i)] {P Q : Partition W n}

def terms (μ : ∀ i, Weights (W i)) (J : ℕ → Type) [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] (P : Partition W n) : Set (Space (Mats W W)) :=
  {x | ∃ (s : Sets J) (R S : Lists W (Common s) n), R.μ = μ ∧ S.μ = μ ∧
    R.Binary ∧ S.Binary ∧ Lists.Suitable R P ∧ Lists.Suitable S P ∧
    image (R.counts S) - image (R.conditional S P P) = x}

lemma finer (hn : Tendsto n U atTop) (h : Q.Finer P) :
    terms μ J P ⊆ terms μ J Q := by
  rintro _ ⟨s,R,S,hr,hs,ha,hb,hp,hq,rfl⟩
  refine ⟨s,R,S,hr,hs,ha,hb,hp.finer h,hq.finer h,?_⟩
  rw [← Lists.projection hn hp hq,Lists.projection hn (hp.finer h) (hq.finer h)]

lemma of_factor (hn : Tendsto n U atTop) (P : Partition W n)
    {x : Space (Mats W W)} (hx : x ∈ indicators μ J n) :
    ∃ Q : Partition W n, Q.Finer P ∧ x ∈ terms μ J Q := by
  obtain ⟨s,R,S,hr,hs,ha,hb,rfl⟩ := hx
  obtain ⟨T,ht,hu⟩ := R.extend P
  obtain ⟨Q,hq,hv⟩ := S.extend T
  refine ⟨Q,hq.trans ht,s,R,S,hr,hs,ha,hb,hu.finer hq,hv,?_⟩
  rw [Lists.projection hn (hu.finer hq) hv]

end Padded
end Subthree.Frob
