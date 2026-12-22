module

public import ANNS.ChapterIII.CurveUniformizedModel
public import ANNS.ChapterIII.EllipticTypeDegree
public import ANNS.ChapterIII.SphereCanonicalDegree
public import ANNS.ChapterIII.PoincareCurvePositivity

/-! # ANNS v1.2 pp.516–517, III.2.177–178. The three types detected by the local canonical calculations -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveUniformization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open WeierstrassPlane
open ANNS.ChapterIII.FiberExpansion
open scoped LinearAlgebra.Projectivization

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}

open Atlas Tangent CurveReference CurveIntegration
attribute [local instance] CurveIndex.carrierCompact

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1)


/-- Only the forward implication from (196). No positivity criterion is used here. -/
theorem degree_of_metric (L : HolBundle.Object A 1) (h : L.data.Metric)
    (hh : h.IsPositive) : 0 < algebraicDegree b (Line.cl L) := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let G := Tangent.Hermitian.choose b
  have e := CurveIntegration.integral_pos G L h hh
  rw [chern_degree L G h,Complex.intCast_re] at e
  exact Int.cast_pos.mp e

variable {p : Y → X} (hp : IsCoveringMap p)
    (u : (Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas)

include b hp u in
theorem genus_of_disk : 1 < genus A := by
  have he : 0 < algebraicDegree b (canonicalClass b) :=
    degree_of_metric b (canonical b) _ (PoincareDescent.positive_original b hp u)
  rw [canonical_degree] at he
  omega

def Spherical (A : Atlas X) : Prop := Nonempty (A.Biholo (standard 1))

def EllipticType (A : Atlas X) : Prop :=
  ∃ P : PeriodPair, Marked P ∧ Nonempty (A.Biholo (torusAtlas P))

def DiskType (A : Atlas X) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : SimplyConnectedSpace Y) (p : Y → X)
     (hp : IsCoveringMap p), Nonempty ((Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas)

include b in
theorem cases_of_model (w : Model A) :
    (genus A = 0 ∧ Spherical A) ∨ (genus A = 1 ∧ EllipticType A) ∨
    (1 < genus A ∧ DiskType A) := by
  cases w with
  | sphere s => exact .inl ⟨SphereDifferential.sphere_genus b s,⟨s⟩⟩
  | torus P hP u =>
    exact .inr (.inl ⟨(EllipticDifferential.onCurve_degree b P.lattice u).2,P,hP,⟨u⟩⟩)
  | hyperbolic hp u =>
    exact .inr (.inr ⟨genus_of_disk b hp u,_,_,inferInstance,_,hp,⟨u⟩⟩)

include b in
theorem genus_types :
    (genus A = 0 ↔ Spherical A) ∧ (genus A = 1 ↔ EllipticType A) ∧
      (1 < genus A ↔ DiskType A) := by
  obtain ⟨w⟩ := uniformized b
  have cases := cases_of_model b w
  refine ⟨⟨fun h ↦ ?_,?_⟩,⟨fun h ↦ ?_,?_⟩,⟨fun h ↦ ?_,?_⟩⟩
  · rcases cases with ⟨_,t⟩|⟨he,_⟩|⟨he,_⟩
    · exact t
    · omega
    · omega
  · rintro ⟨s⟩
    exact SphereDifferential.sphere_genus b s
  · rcases cases with ⟨he,_⟩|⟨_,t⟩|⟨he,_⟩
    · omega
    · exact t
    · omega
  · rintro ⟨P,_,⟨u⟩⟩
    exact (EllipticDifferential.onCurve_degree b P.lattice u).2
  · rcases cases with ⟨he,_⟩|⟨he,_⟩|⟨_,t⟩
    · omega
    · omega
    · exact t
  · rintro ⟨Y,t,sc,p,hp,⟨u⟩⟩
    exact genus_of_disk b hp u

end ANNS.ChapterIII.ComplexGeometry.CurveUniformization
