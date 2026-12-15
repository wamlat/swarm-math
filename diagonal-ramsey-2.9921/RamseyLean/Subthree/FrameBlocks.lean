import Subthree.FrameMoments

/-! Laws of Gaussian subcollections and independence of disjoint
coordinate blocks, including the extra linear coordinate. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

open ProbabilityTheory Finset

lemma split_coordinates {Ω ι A B : Type} [MeasurableSpace Ω] [Fintype A] [Fintype B]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (hi : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (f : A → ι) (g : B → ι) (hd : ∀ i j, f i ≠ g j) :
    IndepFun (fun w i => X (f i) w) (fun w j => X (g j) w) μ := by
  classical
  let S := Finset.univ.image f
  let T := Finset.univ.image g
  have dis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hy
    exact hd i j he.symm
  let F := fun (v : S → ℝ) i => v ⟨f i,mem_image_of_mem _ (mem_univ _)⟩
  let H := fun (v : T → ℝ) j => v ⟨g j,mem_image_of_mem _ (mem_univ _)⟩
  exact (hi.indepFun_finset S T dis hm).comp (φ := F) (ψ := H)
    (by unfold F; fun_prop) (by unfold H; fun_prop)

namespace Frame
variable {n : ℕ} (G : Frame n)

lemma separate : IndepFun G.vector G.Z G.μ := by
  have h := split_coordinates G.joint.independent G.joint.meas some
    (fun _ : Unit => none) (by simp)
  exact h.comp measurable_id (measurable_pi_apply ())

def pair (w : G.Ω) := (G.vector w,G.Z w)

lemma pair_measurable : Measurable G.pair := G.vector_measurable.prodMk G.measZ

lemma pair_law :
    G.μ.map G.pair = (stdLaw (Fin n)).prod (gaussianReal 0 1) := by
  unfold pair
  rw [G.separate.map_prod_eq_prod_map_map G.vector_measurable.aemeasurable
    G.measZ.aemeasurable,G.vector_law,G.normal]

variable {ι : Type} [Fintype ι]

def block (f : ι → Fin n) (w : G.Ω) (i : ι) := G.W (f i) w

omit [Fintype ι] in
lemma block_measurable (f : ι → Fin n) : Measurable (G.block f) :=
  Measurable.of_eval (fun i => G.measW (f i))

lemma block_law {f : ι → Fin n} (hf : Function.Injective f) :
    G.μ.map (G.block f) = stdLaw ι := by
  have he := (G.independent.precomp hf).map_fun_eq_pi_map
    (fun i => (G.measW (f i)).aemeasurable)
  simp only [G.standard] at he
  exact he

lemma blocks {m k : ℕ} (F : Frame (m+k)) :
    F.μ.map (fun w => (F.block (Fin.castAdd k) w,F.block (Fin.natAdd m) w)) =
      (stdLaw (Fin m)).prod (stdLaw (Fin k)) := by
  have hi := split_coordinates F.independent F.measW
    (Fin.castAdd k : Fin m → _) (Fin.natAdd m : Fin k → _) (by
      intro i j h
      have h' := congrArg Fin.val h
      simp at h'
      omega)
  have h : IndepFun (F.block (Fin.castAdd k)) (F.block (Fin.natAdd m)) F.μ := hi
  rw [h.map_prod_eq_prod_map_map (F.block_measurable _).aemeasurable
    (F.block_measurable _).aemeasurable,
    F.block_law (Fin.castAdd_injective _ _),F.block_law (Fin.natAdd_injective _ _)]

end Frame
end Subthree.Regular
