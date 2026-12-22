module

public import ANNS.ChapterIII.RegularIntegralTheorem
public import ANNS.ChapterIII.CompareIntegration

/-! # ANNS III.2.96. An isomorphism over the regular locus for every proper source. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3470000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open ANNS.ChapterIII ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules
open ComplexGeometry.AnalyticGeometry
open LocalCoordinates
open ComplexGeometry.AnalyticGeometry.Integration
open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat
variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k p q : ℕ}
    {A B : Set R.space} {D : Opens (H n)}
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral
open ManifoldSimplexCurrents ManifoldExteriorDerivative
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Centers Form Test basis localForm)
variable (s : Source R A) (u : Param R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p) (c : u.smooth.chart.atlas.Pure p)
    (C : Centers h a) (K : CompactExhaustion R.space)
open Bidegree Bidegree.Frame Metric
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (field carrier)
variable (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p)

/-- A comparison on precisely the part where the modification is an isomorphism. -/
structure Match (s : Source R A) (u : Param R A) where
  iso : s.domain.restrict s.good ≅ u.domain
  agrees : ∀ x : s.good, u.project (iso.hom.val.base x) = s.project x.val

theorem canonical_match (H : IsComplexSpace R) :
    Nonempty (Match s (regularParam H ha)) := by
  have hl : outside s.modification.analytic = locus R A := by
    ext x
    exact not_not
  have he : ∃ e : s.domain.restrict s.good ≅ (subspace R A).restrict (locus R A),
      e.hom ≫ inclusion _ _ = inclusion _ _ ≫ s.map := by
    rw [← hl]
    exact s.regular_iso
  obtain ⟨e,he⟩ := he
  refine ⟨e,fun z => ?_⟩
  exact congrArg (fun f : s.domain.restrict s.good ⟶ subspace R A =>
    (vanishing R A).j (f.val.base z)) he

namespace Match

variable {s u} (d : Match s u)

def homeo : s.good ≃ₜ u.domain.space where
  toFun := d.iso.hom.val.base
  invFun := d.iso.inv.val.base
  left_inv x := congrArg (fun f : s.domain.restrict s.good ⟶ s.domain.restrict s.good =>
    f.val.base x) d.iso.hom_inv_id
  right_inv x := congrArg (fun f : u.domain ⟶ u.domain => f.val.base x) d.iso.inv_hom_id
  continuous_toFun := d.iso.hom.val.base.hom.continuous
  continuous_invFun := d.iso.inv.val.base.hom.continuous

variable [Nonempty (regularPart R A)]

def lift : OpenPartialHomeomorph u.domain.space s.domain.space :=
  d.homeo.symm.toOpenPartialHomeomorph.trans
    (s.good.openPartialHomeomorphSubtypeCoe (Nonempty.map s.regularHomeo.symm inferInstance))

theorem lift_source (x : u.domain.space) : x ∈ d.lift.source := by
  simp [lift]

theorem lift_target : d.lift.target = (s.good : Set s.domain.space) := by
  simp [lift]

theorem lift_continuous : Continuous d.lift :=
  continuous_subtypeVal.comp d.homeo.symm.continuous

theorem project_lift (x : u.domain.space) : s.project (d.lift x) = u.project x :=
  (d.agrees (d.homeo.symm x)).symm.trans (congrArg u.project (d.homeo.apply_symm_apply x))

theorem lift_regular (x : u.domain.space) :
    u.smooth.chart.atlas.RegularAt s.smooth.chart.atlas d.lift x :=
  Modeled.hol_base u.smooth.chart s.smooth.chart (d.iso.inv ≫ inclusion _ _) x

theorem retract_regular {x : s.domain.space} (hx : x ∈ s.good) :
    s.smooth.chart.atlas.RegularAt u.smooth.chart.atlas d.lift.symm x := by
  apply local_regular s.smooth.chart u.smooth.chart d.iso.hom _ hx
    (d.lift.symm.continuousAt (d.lift_target.ge hx))
  intro z
  have he : d.lift (d.homeo z) = z.val := congrArg Subtype.val (d.homeo.symm_apply_apply z)
  exact (congrArg d.lift.symm he.symm).trans (d.lift.left_inv (d.lift_source _))

end Match

end ANNS.ChapterIII.RegularIntegration

