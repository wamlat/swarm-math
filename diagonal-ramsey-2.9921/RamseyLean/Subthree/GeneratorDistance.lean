import Subthree.TransportDistance

/-! A uniform error for each finite index bounds the distance in the Hilbert space to a fixed finite sum of generators. -/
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

open Subthree.Frob.Quad.Partition Ent.Normal
variable {ν : ∀ i, Weights (V i)} {R : ∀ i, W i → V i → ℝ}
  {r : ℕ → ℝ} {u δ c p a H D B C ε : ℝ} {k l : ℕ}
  {z : ∀ i, V i → Vec (I i)}
  {X : Seq (Mats V (IJ I))} {M : Multiplier W V}

theorem distance_sum (M : Multiplier W V) (X : Seq (Mats V (IJ I)))
    (Y : Fin l → Generator W (IJ I) n)
    (h : ∀ᶠ i in U, dist (M.T i * X.val i) (-(∑ j, (Y j).vector.val i)) ^ 2 ≤ ε) :
    dist ((M.left (IJ I)).lift (image X)) (-(∑ j, (Y j).elem)) ^ 2 ≤ ε := by
  let T := ∑ j, (Y j).vector
  have he : image (-T) = -(∑ j, (Y j).elem) := by
    have hu : image (-T) = -image T := map_neg (Ultra.quotient _) T
    rw [hu,show T = _ from rfl,Ultra.image_sum]
    rfl
  rw [← he,Maps.lift_image]
  apply le_of_tendsto ((image_dist _ _).pow 2)
  filter_upwards [h] with i hi
  change dist (M.T i * X.val i) (-T.val i) ^ 2 ≤ ε
  simp only [T,Ultra.Seq.sum_val]
  exact hi

end Quad
end Subthree.Frob
