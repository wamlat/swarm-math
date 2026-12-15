import Subthree.RetainGenerators

/-! The list assumptions, chosen observations and refinement estimates can all be preserved with the same prediction formulas. -/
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

def suitableAt (R : Lists W I n) (P : Partition W n) (L : Filter ℕ) :=
  ∃ Z : Lists.Observation R, ∀ᶠ i in L, Family (R.μ i) (R.f i) (n i) R.k R.C ∧
    size (Z.r i) ≤ Z.b (n i) ∧
    Accurate (R.μ i) (R.f i) (n i) R.k R.C (Rates.penalty (n i)) (Z.r i) (Z.z i) ∧
    Refines (P.part i) (Z.z i)

lemma keep_suitable {R : Lists W I n} (h : Lists.Suitable R P) :
    Retain (fun L => suitableAt R P L) := by
  obtain ⟨Z,hz⟩ := h
  exact (Retain.event (R.valid.and (Z.size_le.and (Z.accurate.and hz)))).mono
    fun L g => ⟨Z,g⟩

def kernelsAt (μ : ∀ i, Weights (W i)) (J : ℕ → Type) [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] (P : Partition W n) (L : Filter ℕ) : Set (Quad.Kernels W) :=
  {K | ∃ (s : Sets J) (R S : Lists W (Common s) n), R.μ = μ ∧ S.μ = μ ∧
    R.Binary ∧ S.Binary ∧ suitableAt R P L ∧ suitableAt S P L ∧
    K = fun i w v => matchesAt (R.f i) (S.f i) w v -
      (law (μ i) (P.part i) w).mean (fun x =>
        (law (μ i) (P.part i) v).mean (matchesAt (R.f i) (S.f i) x))}

lemma keep_prediction {K : Quad.Kernels W} (h : K ∈ Submodule.span ℝ (kernels μ J P)) :
    Retain fun L => K ∈ Submodule.span ℝ (kernelsAt μ J P L) := by
  refine Retain.span (T := kernels μ J P) ?_ h
  rintro _ ⟨s,R,S,hr,hs,br,bs,hp,hq,rfl⟩
  exact ((keep_suitable hp).and (keep_suitable hq)).mono fun L hu =>
    ⟨s,R,S,hr,hs,br,bs,hu.1,hu.2,rfl⟩


end Padded

end Subthree.Frob
