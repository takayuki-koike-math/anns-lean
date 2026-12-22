module

public import ANNS.ChapterIII.SurfaceFrameBlowup

/-! # ANNS III.2.71–72. Locally closed germs and the closure of a difference -/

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

theorem closure_le (h : Branches.Analytic R x P) (hw : setGerm R x W ≤ P) :
    setGerm R x (closure W) ≤ P := by
  obtain ⟨U,hu,k,f,rfl⟩ := h
  let G := ZeroSet (R := R) f
  have ha : Branches.Analytic R x (setGerm R x G) := ⟨U,hu,k,f,rfl⟩
  rw [← ha.closure]
  have he : ∀ᶠ z in 𝓝 x, z ∈ W → z ∈ G := set_le.mp hw
  apply set_le.mpr
  filter_upwards [he.eventually_nhds] with y hy hcy
  apply mem_closure_iff_nhds.mpr
  intro V hv
  obtain ⟨p,⟨hp,hp'⟩,hpw⟩ := mem_closure_iff_nhds.mp hcy (V ∩ _) (inter_mem hv hy)
  exact ⟨p,hp,hp' hpw⟩

theorem closure_sdiff_le (h : Branches.Analytic R x P)
    (hb : setGerm R x W ≤ setGerm R x E ⊔ P) :
    setGerm R x (closure (W \ E)) ≤ P := by
  apply closure_le h
  obtain ⟨U,hu,k,f,rfl⟩ := h
  change setGerm R x W ≤ setGerm R x (E ∪ ZeroSet (R := R) f) at hb
  apply set_le.mpr
  filter_upwards [set_le.mp hb] with y hy hye
  exact (hy hye.1).resolve_left hye.2

theorem ideal_sdiff (h : IsComplexSpace R) (W E : Set R.space) :
    (vanishing R E).atPoint x ⊓ (vanishing R (closure (W \ E))).atPoint x ≤
      (vanishing R W).atPoint x := by
  rw [← germIdeal_eq,← germIdeal_eq,← germIdeal_eq,← ideal_sup h]
  apply germ_antitone x
  change setGerm R x W ≤ setGerm R x (E ∪ closure (W \ E))
  exact set_le.mpr (Eventually.of_forall fun y hy =>
    or_iff_not_imp_left.mpr fun he => subset_closure ⟨hy,he⟩)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
