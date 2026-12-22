module

public import ANNS.ChapterIII.SmoothStageCoordinates

/-! # ANNS III.2.71–72. The ambient and exceptional dimensions above every point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter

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
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}

theorem divisor_of_form (d : BlowsUp (vanishing R Z) π) (a : Form R Z x m (n+1))
    (hy : π.val.base y = x) (hx : x ∈ Z) :
    DivisorAt T (π.val.base ⁻¹' Z) y (m+n) := by
  obtain ⟨⟨P⟩,⟨Q⟩⟩ := factors m n
  obtain ⟨C,u,⟨A⟩,⟨B⟩⟩ := model_squares P Q a d
  obtain ⟨z,hz⟩ := A.above (x := y) ⟨a.center,a.here.trans hy.symm⟩
  rw [← hz]
  apply (transport A B (coordinates_set P a) z).mpr
  apply model_at P Q
  change z ∈ B.lift.val.base ⁻¹' ((project P Q).val.base ⁻¹' axis P)
  rw [← B.compare_set,← coordinates_set P a,A.compare_set]
  change π.val.base (A.lift.val.base z) ∈ Z
  rwa [hz,hy]

theorem above (h : IsComplexManifold R) (a : Stage π Z)
    (hy : π.val.base y ∈ Z) :
    ∃ k, ModeledAt R (π.val.base y) (k+1) ∧ DivisorAt T (π.val.base ⁻¹' Z) y k := by
  obtain ⟨m,n,⟨b⟩⟩ := Adapted.form h a.smooth a.over.downstairs hy
  exact ⟨m+n,by rw [Nat.add_assoc]; exact b.dimension,
    divisor_of_form (universal a) b rfl hy⟩

theorem away_iff (a : Away π Z) (hy : π.val.base y ∉ Z) :
    ModeledAt T y n ↔ ModeledAt R (π.val.base y) n := by
  obtain ⟨U,i,hi,he,hc⟩ := a
  obtain ⟨z,rfl⟩ := he.ge (show y ∈ π.val.base ⁻¹' Zᶜ from hy)
  exact (ModeledAt.open_iff i).trans (ModeledAt.open_iff (i ≫ π)).symm

theorem dimension (h : IsComplexManifold R) (a : Stage π Z) (y : T.space) :
    ModeledAt T y n ↔ ModeledAt R (π.val.base y) n := by
  by_cases hy : π.val.base y ∈ Z
  · obtain ⟨r,hr,hu⟩ := above h a hy
    exact ⟨fun t => (hu.1.unique t) ▸ hr,fun t => (hr.unique t) ▸ hu.1⟩
  exact away_iff a.over.away hy

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
