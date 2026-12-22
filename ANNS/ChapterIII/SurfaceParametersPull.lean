module

public import ANNS.ChapterIII.SurfaceParametersAxis

/-! # ANNS III.2.71–72. Changing the ambient space by a local isomorphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open Atlas.ChartModel
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {B C : Set X}
open IsLocalRing LocalCoordinates
open Branches ANNS.ChapterIII.Biholomorphic
open QuotientCoherence (germAt)
variable {a b : LocalRing M.object p}

theorem map_linear {D F : Type} [CommRing D] [CommRing F] [IsLocalRing D] [IsLocalRing F]
    {f : D →+* F} (hf : Function.Bijective f)
    {a : D} (ha : a ∉ maximalIdeal D ^ 2) : f a ∉ maximalIdeal F ^ 2 := by
  rw [← map_maximalIdeal_of_surjective f hf.2,← Ideal.map_pow]
  intro he
  have hm : a ∈ Ideal.comap f (Ideal.map f (maximalIdeal D ^ 2)) := he
  rw [(maximalIdeal D ^ 2).comap_map_of_bijective f hf] at hm
  exact ha hm

theorem Equation.pull (h : IsComplexSpace R) (g : IsComplexSpace T)
    (hw : AnalyticSubset R W) (hf : Function.Bijective (sharp π y))
    {a : LocalRing R (π.val.base y)} (q : Equation R W (π.val.base y) a) :
    Equation T (π.val.base ⁻¹' W) y (sharp π y a) := by
  refine ⟨fun he => q.nz (hf.1 (he.trans (map_zero _).symm)),?_⟩
  rw [preimage_bijective h g hw hf,q.ideal,Ideal.map_span,image_singleton]

theorem LinearAt.pull (h : IsComplexSpace R) (g : IsComplexSpace T)
    (hw : AnalyticSubset R W) (hf : Function.Bijective (sharp π y))
    (hl : LinearAt R W (π.val.base y)) : LinearAt T (π.val.base ⁻¹' W) y := by
  obtain ⟨a,q,ha⟩ := hl
  exact ⟨_,q.pull h g hw hf,map_linear hf ha⟩

theorem LinearAt.away (b : Over π E) (hw : AnalyticSubset R W) (hy : π.val.base y ∉ E)
    (hl : LinearAt R W (π.val.base y)) : LinearAt T (strict π E W) y := by
  obtain ⟨a,q,ha⟩ := hl
  exact ⟨_,q.away b hw hy,map_linear (b.away.stalk hy) ha⟩

theorem LinearAt.congr (hl : LinearAt R W x) (he : W =ᶠ[𝓝 x] Z) : LinearAt R Z x := by
  obtain ⟨a,q,ha⟩ := hl
  exact ⟨a,⟨q.nz,(vanishing_congr he).symm.trans q.ideal⟩,ha⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
