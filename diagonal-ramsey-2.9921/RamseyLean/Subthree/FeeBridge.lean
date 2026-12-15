import Subthree.Catalogue
import Subthree.RecordBridge

/-! The old Covered obligation for every limiting model is now
obtained from bounds for a single universal cost function. -/
noncomputable section
namespace Subthree
open Marginal Numeric
variable {s : Setting} {P : Plan s} {r : Run P} {L : Lift r} {F : Cost}

theorem covered_of_fees (hp : Listed P) (hc : L.Calibrated) (hk : Uses L F)
    (hs : Scales F) (hf : Fees F) : Covered L.a := by
  obtain ⟨b,hb,o,x,y,hu,ho,v,hv,hv',hi⟩ := hp
  obtain ⟨e,he,rfl⟩ := located hb
  exact e.witness.covers e.block hc hk hs e.checked (hf e he) hu ho hv hv' hi

/-- The cover, log, exponential, slope and both branch budget tests
in this implication are verified within the kernel for every entry. -/
theorem of_fees (fourier : FourierBounds) (F : Cost) (scaling : Scales F) (fees : Fees F)
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (represent : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Represented)
    (cost : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      Uses (build P hp r) F) : Conclusion := by
  apply of_records fourier build represent
  intro s P hp r
  exact covered_of_fees hp (represent P hp r).calibration (cost P hp r) scaling fees

end Subthree
