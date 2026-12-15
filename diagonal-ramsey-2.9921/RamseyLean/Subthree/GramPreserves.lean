import Subthree.GramOperator

/-! The bounded scalar converges along the same ultrafilter.
Transport in both directions therefore implies invariance for the
scaled Gram operator. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Multiplier
variable {A : Multiplier I K} {t : ℕ → ℝ}

lemma Scaling.acts (h : A.Scaling n t) (x : Space (Mats I J)) :
    (square h).act J x = limit t • (A.left J).lift ((A.adj.left J).lift x) := by
  obtain ⟨u,rfl⟩ := representative x
  rw [RowOp.act,Maps.lift_image,Maps.lift_image,Maps.lift_image,← Ultra.image_smul]
  apply (image_eq _ _).mpr
  have ht : Bounded t := ⟨1,Eventually.of_forall h.abs⟩
  have hz := (ht.converges.sub_const (limit t)).abs.mul
    (image_norm ((A.left J).sectionMap ((A.adj.left J).sectionMap u)))
  rw [sub_self,abs_zero,zero_mul] at hz
  apply hz.congr'
  filter_upwards with i
  change |t i - limit t| * ‖A.T i * ((A.T i)ᵀ * u.val i)‖ =
    dist ((t i • (A.T i * (A.T i)ᵀ)) * u.val i) (limit t • (A.T i * ((A.T i)ᵀ * u.val i)))
  rw [dist_eq_norm_sub,Matrix.smul_mul,Matrix.mul_assoc,← sub_smul,norm_smul,Real.norm_eq_abs]

theorem Scaling.preserves (h : A.Scaling n t) {G : Set (Generator I J n)}
    {M : Submodule ℝ (Space (Mats K J))} (ht : A.Transport (Support.span G) M) :
    Generator.Preserves (square h) G := by
  intro X hx
  rw [h.acts]
  exact Submodule.smul_mem _ _ (ht.col _ (ht.row _ (Support.in_span hx)))

end Multiplier
end Subthree.Frob
