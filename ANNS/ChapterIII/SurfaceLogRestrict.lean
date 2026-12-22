module

public import ANNS.ChapterIII.SurfaceLogOpen

/-! # ANNS III.2.71–72. Restricting the entire factorization over the good open set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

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
open ANNS.ChapterIII.Coherence IdentityGluing
open Curve
attribute [local instance] Square.immersion
variable {K : Set R.space} {U V : Opens R.space}

theorem LogAlong.on_open (a : LogAlong I K π n)
    (hv : ∀ y ∈ π.val.base ⁻¹' (V : Set R.space), y ∈ π.val.base ⁻¹' I.support →
      SimpleAt T (π.val.base ⁻¹' I.support) y)
    (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (hr : range i.val.base ⊆ (V : Set R.space)) :
    ∃ (L : LocRingSpC) (ρ : L ⟶ S), LogResolution (extendIdeal i I) ρ := by
  obtain ⟨L,ρ,m,_,t,g,⟨D⟩⟩ := smooth_steps i a.steps a.smooth
  have hi := invertible_pull D.lift a.invertible
  rw [D.ideal] at hi
  refine ⟨L,ρ,g,⟨m,?_⟩,?_,hi,?_⟩
  · rwa [extend_support]
  · rw [extend_support]
    exact OpenRestriction.modification D a.proper
  have hH := support_of_invertible g hi
  rw [extend_support] at hH
  apply simple_of_points hH
  rw [extend_support,D.compare_set]
  intro z hz
  have hv' : D.lift.val.base z ∈ π.val.base ⁻¹' (V : Set R.space) :=
    (D.compare_set (V : Set R.space)).le (show z ∈ ρ.val.base ⁻¹' i.val.base ⁻¹' (V : Set R.space) from
      hr ⟨ρ.val.base z,rfl⟩)
  exact SimpleAt.open_pull (y := z) D.lift (example_2_31_i a.smooth) (example_2_31_i g)
    (analytic_preimage a.proper.analytic π) (hv _ hv' hz)

/-- Return to the original ambient space after shrinking twice. -/
theorem surface_neighbourhood (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K)
    (hd : ∀ z ∈ K ∩ I.support, ModeledAt R z 2) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U), LogResolution (Resolution.restrict I U) π := by
  obtain ⟨U,hu,T,π,n,a⟩ := log_along_near h hi hn hc hd
  obtain ⟨V,hv,hs⟩ := a.near
  let i := inclusion R U
  let W : Opens R.space := ⟨i.val.base '' (V : Set (R.restrict U).space),(embedding i).isOpenMap _ V.isOpen⟩
  have hw : K ⊆ W := fun x hx => ⟨⟨x,hu hx⟩,hv (show (⟨x,hu hx⟩ : (R.restrict U).space) ∈
    i.val.base ⁻¹' K from hx),rfl⟩
  obtain ⟨l,hl,he⟩ := sub_open (inclusion R W) i (by
    rw [OpenLift.incl_range]; exact image_subset_range _ _)
  have hr : range l.val.base ⊆ (V : Set (R.restrict U).space) := by
    rintro _ ⟨z,rfl⟩
    have e : i.val.base (l.val.base z) = (inclusion R W).val.base z := by
      change (l ≫ i).val.base z = _
      rw [he]
    obtain ⟨w,hw',eq⟩ := show i.val.base (l.val.base z) ∈ W from e.symm ▸
      (show (inclusion R W).val.base z ∈ W from z.property)
    exact (embedding i).injective eq ▸ hw'
  have hid : extendIdeal l (Resolution.restrict I U) = Resolution.restrict I W := by
    change extendIdeal l (extendIdeal i I) = extendIdeal (inclusion R W) I
    rw [← extend_comp,he]
  obtain ⟨L,ρ,b⟩ := a.on_open hs l hr
  rw [hid] at b
  exact ⟨W,hw,L,ρ,b⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
