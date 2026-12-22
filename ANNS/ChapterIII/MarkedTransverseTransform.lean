module

public import ANNS.ChapterIII.MarkedPanelTransverse

/-! # ANNS III.2.71–72. Transverse control of successive ideals survives an arbitrary admissible blowup -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat
variable {p : Ω}

open Monomial Adapted
attribute [local instance] Form.immersion Panel.immersion
variable {a : Form R Z x m (n+1)}
variable {A B M : FiniteIdeal R} (h : IsComplexManifold R) (b : Stage π Z)

include h in
theorem TransverseAlong.up (e : TransverseAlong M A B) (u : AlongCenter M.ideal Z 1)
    (v : AlongCenter A.ideal Z (d+1)) (w : AlongCenter B.ideal Z d) :
    TransverseAlong (M.up b u) (A.up b v) (B.up b w) := by
  intro y hy
  by_cases t : π.val.base y ∈ Z
  · obtain ⟨m,n,⟨a⟩⟩ := Adapted.form h b.smooth b.over.downstairs t
    obtain ⟨c⟩ := panel_at a (RegularCenter.universal b) (y := y) rfl
    exact e.on_panel h b u v w c hy
  obtain ⟨L,i,_,he,_⟩ := b.over.away
  obtain ⟨z,rfl⟩ := he.ge (show y ∈ π.val.base ⁻¹' Zᶜ from t)
  apply (transverse_open i z).mp
  have g : TransverseAlong ((M.up b u).pull i) ((A.up b v).pull i) ((B.up b w).pull i) := by
    rw [along_off b u i he,along_off b v i he,along_off b w i he]
    exact e.pull (i ≫ π)
  exact g z ((extend_support i (M.up b u).ideal).ge hy)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
