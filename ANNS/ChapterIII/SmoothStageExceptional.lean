module

public import ANNS.ChapterIII.SmoothStageModel

/-! # ANNS III.2.71–72. Smoothness and the two dimensions in the product model -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1930000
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


variable (P : Data (affine m) (affine (n+1)))
variable (Q : Data (affine m) (totalModel n))

def DivisorAt (R : LocRingSpC) (Z : Set R.space) (x : R.space) (r : ℕ) : Prop :=
  ModeledAt R x (r+1) ∧ SmoothLocus.At R Z x r

theorem DivisorAt.open_iff (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (Z : Set R.space) (y : T.space) :
    DivisorAt R Z (i.val.base y) r ↔ DivisorAt T (i.val.base ⁻¹' Z) y r :=
  and_congr (ModeledAt.open_iff i) (SmoothLocus.open_iff i Z)

theorem DivisorAt.codim (a : DivisorAt R Z x r) : Codimension.atPoint R Z x = 1 := by
  rw [atPoint_eq (Dimension.smooth a.1) a.2.dimension]
  omega

theorem model_at (z : Q.obj.space) (hz : z ∈ (project P Q).val.base ⁻¹' axis P) :
    DivisorAt Q.obj ((project P Q).val.base ⁻¹' axis P) z (m+n) := by
  rw [inverse_axis] at hz ⊢
  let c := standard n
  have a := point_over c
  have hl : ModeledAt (affine m) (Q.left.val.base z) m := model_pure _ _
  have hr : ModeledAt c.atlas.object (Q.right.val.base z) (n+1) :=
    Eq.mp (congrArg (ModeledAt c.atlas.object (Q.right.val.base z))
      (c.dimensions ⟨Q.right.val.base z,hz⟩).2.2) (c.atlas.modeledAt _)
  have h := Q.dimension hl hr
  rw [← Nat.add_assoc] at h
  exact ⟨h,Q.fiber_dimension (example_2_31_i (affine_manifold m))
    (Components.manifold_reduced (affine_manifold m)) a.source
    (analytic_preimage a.analytic c.morphism) hl (smooth_exceptional c _ hz)⟩

theorem transport {G C : LocRingSpC} {i : G ⟶ R} {j : G ⟶ L} {u : C ⟶ G}
    (a : IdentityGluing.Square i u π) (b : IdentityGluing.Square j u ρ)
    {W : Set L.space} (he : i.val.base ⁻¹' Z = j.val.base ⁻¹' W) (z : C.space) :
    DivisorAt T (π.val.base ⁻¹' Z) (a.lift.val.base z) r ↔
    DivisorAt S (ρ.val.base ⁻¹' W) (b.lift.val.base z) r := by
  rw [DivisorAt.open_iff a.lift,DivisorAt.open_iff b.lift,← a.compare_set,← b.compare_set,he]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
