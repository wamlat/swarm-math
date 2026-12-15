import Subthree.RepresentSpan

/-! The actual binary count minus its conditional expectation over the two observed cells is a representative of each predicted term. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
open Overlaps Labels Observe
namespace Padded
variable {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
  [∀ i, DecidableEq (J i)] {μ : ∀ i, Weights (W i)} {P : Partition W n}

def kernels (μ : ∀ i, Weights (W i)) (J : ℕ → Type) [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] (P : Partition W n) : Set (Quad.Kernels W) :=
  {K | ∃ (s : Sets J) (R S : Lists W (Common s) n), R.μ = μ ∧ S.μ = μ ∧
    R.Binary ∧ S.Binary ∧ Lists.Suitable R P ∧ Lists.Suitable S P ∧
    K = fun i w v => matchesAt (R.f i) (S.f i) w v -
      (law (μ i) (P.part i) w).mean (fun x =>
        (law (μ i) (P.part i) v).mean (matchesAt (R.f i) (S.f i) x))}

theorem kernel_lift (v : Space (Mats W W)) (h : v ∈ terms μ J P) :
    ∃ K ∈ kernels μ J P, Quad.represents μ K v := by
  obtain ⟨s,R,S,hr,hs,br,bs,hp,hq,rfl⟩ := h
  refine ⟨_,⟨s,R,S,hr,hs,br,bs,hp,hq,rfl⟩,
    R.counts S - R.conditional S P P,map_sub (Ultra.quotient _) _ _,?_⟩
  filter_upwards with i
  change (R.counts S).val i - (R.conditional S P P).val i = _
  rw [Lists.count_value,Lists.conditional_value,hr,hs,encode_sub]


end Padded

end Subthree.Frob
