import Subthree.PivotExpansion

/-! The linear approximation and its error estimate pass from each factor to their independent product. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Pivot
open Retain
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {x z : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
  {X Y : ∀ i, Matrix (I i) (J i) ℝ} {Z : ∀ i, Matrix (J i) (K i) ℝ}
  {B C M ε δ a b : ℝ}

variable {f : ∀ i, W i → Vec (I i)} {g t : ∀ i, W i → Vec (J i)}
  {u : ∀ i, Vec (I i)} {v : ∀ i, Vec (J i)} {e : ∀ i, I i × J i ≃ L i}

theorem Expansion.pair (hf : Expansion μ n f u x) (hg : Expansion μ n g v y)
    (e : ∀ i, I i × J i ≃ L i) :
    Expansion μ n (fun i => paired (e i) (f i) (g i))
      (fun i => Tensor.box (e i) (u i) (v i))
      (fun i => linearPair (e i) (u i) (v i) (x i) (y i)) := by
  refine ⟨fun i => ?_,hf.full.pair hg.full e,?_,?_,?_⟩
  · rw [box_norm,hf.unit,hg.unit,mul_one]
  · exact (hf.moments.pair hg.constant e).add (hf.constant.pair hg.moments e)
  · exact (hf.linear.unit e v hg.unit).add (hg.linear.unit_left e u hf.unit)
  have he₁ := hf.error.pair e (hf.centered.sub hf.moments 4) (hg.full 8)
  have he₂ := hg.error.pair_left e (hf.constant.add hf.moments 8)
    (hg.centered.sub hg.moments 4)
  simp_rw [product_sub]
  exact (he₁.add he₂).add (hf.linear.pair hg.linear e)

lemma linear_sub {I J L W : Type} (e : I × J ≃ L) (u : Vec I) (v : Vec J)
    (x z : W → Vec I) (y t : W → Vec J) (w : W) :
    linearPair e u v x y w - linearPair e u v z t w =
      paired e (fun w => x w - z w) (fun _ => v) w +
        paired e (fun _ => u) (fun w => y w - t w) w := by
  ext
  simp only [paired,linearPair,Tensor.box,Tensor.vec,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply]
  ring

theorem Columns.linear_pair (hx : Columns μ n (fun i w => x i w - z i w))
    (hy : Columns μ n (fun i w => y i w - t i w))
    (hf : AllMoments μ x) (hg : AllMoments μ y) (hz : AllMoments μ z) (ht : AllMoments μ t)
    (hu : AllMoments μ (fun i _ => u i)) (hv : AllMoments μ (fun i _ => v i))
    (e : ∀ i, I i × J i ≃ L i) :
    Columns μ n (fun i w => linearPair (e i) (u i) (v i) (x i) (y i) w -
      linearPair (e i) (u i) (v i) (z i) (t i) w) := by
  simp_rw [linear_sub]
  exact (hx.pair e (hf.sub hz 4) (hv 8)).add (hy.pair_left e (hu 8) (hg.sub ht 4))


end Pivot

end Residual

end Subthree.Frob
