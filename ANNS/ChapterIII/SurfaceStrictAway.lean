module

public import ANNS.ChapterIII.SurfaceStrictBlowup

/-! # ANNS III.2.71–72. Equations away from the exceptional locus -/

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
open Branches
variable {s w : LocalRing R x} {Q P : SetGerm R x}

theorem radical_image {D F : Type} [CommRing D] [CommRing F] {f : D →+* F}
    (hf : Function.Bijective f) {J : Ideal D} (hj : J.IsRadical) :
    (Ideal.map f J).IsRadical := by
  rintro z ⟨n,hz⟩
  obtain ⟨a,rfl⟩ := hf.2 z
  rw [← map_pow] at hz
  have he : a ^ n ∈ Ideal.comap f (Ideal.map f J) := hz
  rw [J.comap_map_of_bijective f hf] at he
  exact Ideal.mem_map_of_mem f (hj (show a ∈ J.radical from ⟨n,he⟩))

theorem preimage_bijective (h : IsComplexSpace R) (g : IsComplexSpace T)
    (hw : AnalyticSubset R W) (hf : Function.Bijective (sharp π y)) :
    (vanishing T (π.val.base ⁻¹' W)).atPoint y =
      Ideal.map (sharp π y) ((vanishing R W).atPoint (π.val.base y)) := by
  rw [preimage_ideal h g hw,(radical_image hf (vanishing_radical _ _ _)).radical]

theorem strict_off_germ (b : Over π E) (hw : AnalyticSubset R W) (hy : π.val.base y ∉ E) :
    strict π E W =ᶠ[𝓝 y] π.val.base ⁻¹' W := by
  filter_upwards [((analytic_closed b.analytic).preimage
    π.val.base.hom.continuous).isOpen_compl.mem_nhds
      (show y ∈ (π.val.base ⁻¹' E)ᶜ from hy)] with z hz
  exact strict_off π (analytic_closed hw) hz

theorem strict_away (b : Over π E) (hw : AnalyticSubset R W) (hy : π.val.base y ∉ E) :
    (vanishing T (strict π E W)).atPoint y =
      Ideal.map (sharp π y) ((vanishing R W).atPoint (π.val.base y)) :=
  (vanishing_congr (strict_off_germ b hw hy)).trans
    (preimage_bijective b.target b.source hw (b.away.stalk hy))

theorem Equation.away (b : Over π E) (hw : AnalyticSubset R W) (hy : π.val.base y ∉ E)
    {a : LocalRing R (π.val.base y)} (q : Equation R W (π.val.base y) a) :
    Equation T (strict π E W) y (sharp π y a) := by
  refine ⟨fun he => q.nz ((b.away.stalk hy).1 (he.trans (map_zero _).symm)),?_⟩
  rw [strict_away b hw hy,q.ideal,Ideal.map_span,image_singleton]

theorem TBound.away (b : Over π E) (hw : AnalyticSubset R W) (hy : π.val.base y ∉ E)
    (t : TBound R W (π.val.base y) n) : TBound T (strict π E W) y n := by
  obtain ⟨a,q,he⟩ := t
  refine ⟨_,q.away b hw hy,?_⟩
  let e := RingEquiv.ofBijective (sharp π y) (b.away.stalk hy)
  have hj : Ideal.map (sharp π y) (tj R _ a) = tj T y (sharp π y a) :=
    jac_map e (compatible π y) a
  rw [← hj]
  exact (colength_image _ (b.away.stalk hy).2 _).trans he

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
