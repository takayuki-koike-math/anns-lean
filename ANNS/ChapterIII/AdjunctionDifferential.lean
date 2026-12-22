module

public import ANNS.ChapterIII.AdjunctionMap
public import ANNS.ChapterIII.BundleTransport

/-! # ANNS III.2.145 and Exercise III.3(i). The true manifold differential read in any two coordinate frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

open Atlas
variable {m n : ℕ} (a : A.Pure n) (b : B.Pure m) (F : Y → X)
    {p p' y : Y} {q q' x : X}

abbrev TA (a : A.Pure n) := Tangent.bundle a

theorem read_velocity (x q : X) (hq : x ∈ (a.coord q).source) :
    letI := a.charted
    ∀ v : TangentSpace 𝓘(ℂ,H n) x,
      (TA a).data.read q x v = a.velocity x q x (tangentSpaceCastModel 𝓘(ℂ,H n) x v) := by
  let := a.charted
  let := a.complex 1
  intro v
  rw [(TA a).data.read_apply (i:=q) hq,← a.holomorphic_velocity]
  rfl

def inclusionMap (y : Y) : (TA b).V y →ₗ[ℂ] (TA a).V (F y) := by
  letI := b.charted
  letI := a.charted
  exact (mfderiv 𝓘(ℂ,H m) 𝓘(ℂ,H n) F y).toLinearMap

theorem inclusion_coord (f : B.Regular A F) (hp : y ∈ (b.coord p).source)
    (hq : F y ∈ (a.coord q).source) (v : (TA b).V y) :
    (TA a).data.read q (F y) (inclusionMap a b F y v) =
      mapD a b F p q y ((TA b).data.read p y v) := by
  let := b.charted
  let := a.charted
  rw [read_velocity a _ q hq,read_velocity b _ p hp]
  change a.velocity _ _ _ (tangentSpaceCastModel 𝓘(ℂ,H n) (F y)
    (mfderiv 𝓘(ℂ,H m) 𝓘(ℂ,H n) F y v)) = _
  rw [b.mfderiv_complex a f,← mapD_at,mapD_change a b F f (b.mem y) (a.mem _) hp hq]

theorem inclusion_injective (f : B.Immersion A F) (y : Y) : Injective (inclusionMap a b F y) :=
  (b.tangent_test a f.regular y).mp (f y)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction