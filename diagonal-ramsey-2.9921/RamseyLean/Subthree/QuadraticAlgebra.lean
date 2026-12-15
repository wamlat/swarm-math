import Subthree.QuadraticSpan

/-! Uniformly operator bounded preservers and their transposes
form a unital coefficient algebra. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Quad
open Overlaps Tensor

variable {V W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {x y : ∀ i, W i → Vec (I i)}

variable {R S : CoeffSeq I}

lemma Moves.identity [∀ i, DecidableEq (I i)] :
    Moves μ n (fun i => (1 : Mats (IJ I) (IJ I) i)) := by
  intro Z hZ
  have he : act (fun _ => 1) Z = Z := funext fun i => Matrix.mul_one _
  rw [he]
  exact hZ

lemma Moves.plus (h : Moves μ n R) (g : Moves μ n S) : Moves μ n (fun i => R i + S i) := by
  intro Z hZ
  have he : act (fun i => R i + S i) Z = act R Z + act S Z :=
    funext fun i => Matrix.mul_add _ _ _
  rw [he]
  exact Submodule.add_mem _ (h Z hZ) (g Z hZ)

lemma Moves.times (h : Moves μ n R) (g : Moves μ n S) : Moves μ n (fun i => R i * S i) := by
  intro Z hZ
  have he : act (fun i => R i * S i) Z = act S (act R Z) :=
    funext fun i => (Matrix.mul_assoc (Z i) (R i) (S i)).symm
  rw [he]
  exact g _ (h Z hZ)

lemma Moves.scale (h : Moves μ n R) (c : ℝ) : Moves μ n (fun i => c • R i) := by
  intro Z hZ
  have he : act (fun i => c • R i) Z = c • act R Z :=
    funext fun i => Matrix.mul_smul (Z i) c (R i)
  rw [he]
  exact Submodule.smul_mem _ c (h Z hZ)

def algebra (μ : ∀ i, Weights (W i)) (I : ℕ → Type) [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] (n : ℕ → ℕ) : Coeff (IJ I) where
  carrier := {R | Moves μ n R ∧ Moves μ n (fun i => (R i)ᵀ) ∧
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ i in U, Op (R i) c}
  bounded := fun _ h => h.2.2
  unit := by
    refine ⟨Moves.identity,?_,1,zero_le_one,Eventually.of_forall fun i => ?_⟩
    · simpa only [Matrix.transpose_one] using (Moves.identity (I := I) (μ := μ) (n := n))
    intro K _ X
    rw [Matrix.one_mul,one_mul]
  plus := by
    rintro X Y ⟨hx,hu,a,ha,hA⟩ ⟨hy,hv,b,hb,hB⟩
    refine ⟨hx.plus hy,?_,a+b,add_nonneg ha hb,(hA.and hB).mono fun _ h => Op.add h.1 h.2⟩
    simpa only [Matrix.transpose_add] using hu.plus hv
  times := by
    rintro X Y ⟨hx,hu,a,ha,hA⟩ ⟨hy,hv,b,hb,hB⟩
    refine ⟨hx.times hy,?_,a*b,mul_nonneg ha hb,(hA.and hB).mono fun _ h => Op.trans h.1 ha h.2⟩
    simpa only [Matrix.transpose_mul] using hv.times hu
  scale := by
    rintro c X ⟨hx,hu,a,ha,hA⟩
    refine ⟨hx.scale c,?_,|c| * a,by positivity,hA.mono fun _ h => Op.smul h c⟩
    simpa only [Matrix.transpose_smul] using hu.scale c
  adj := by
    rintro X ⟨hx,hu,a,ha,hA⟩
    refine ⟨hu,?_,a,ha,hA.mono fun _ h => Op.transpose h ha⟩
    simpa only [Matrix.transpose_transpose] using hx

end Quad
end Subthree.Frob
