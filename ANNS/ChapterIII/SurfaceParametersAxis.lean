module

public import ANNS.ChapterIII.SurfaceParametersChoice

/-! # ANNS III.2.71–72. The zero germ of a prescribed coordinate -/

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

theorem axis_zero (h : IsComplexSpace M.object) (c : Center M p 1) (i : Fin 2) :
    zeroGerm h (Ideal.span {coordinate c i}) =
      setGerm M.object p {z | c.e z i = 0} := by
  let f : Fin 1 → Sections M.object.space (window c) := fun _ => sectionCoord c i
  have he : Ideal.span {coordinate c i} =
      generatedAt (R := M.object) f (show p ∈ window c from c.mem) := by
    unfold f
    rw [represent,generatedAt,Set.range_const]
  rw [he,zeroGerm_eq,setGerm_eq]
  filter_upwards [(window c).isOpen.mem_nhds (show p ∈ window c from c.mem)] with z hz
  rw [zeros_iff _ hz]
  change (∀ _ : Fin 1, M.object.value (U := window c) ⟨z,hz⟩ (sectionCoord c i) = 0) ↔ _
  rw [Atlas.value]
  exact ⟨fun e => e 0,fun e _ => e⟩

theorem Equation.axis (q : Equation M.object B p a)
    (h : IsComplexSpace M.object) (hb : AnalyticSubset M.object B)
    (c : Center M p 1) (i : Fin 2) (he : coordinate c i = a) :
    ∀ᶠ z in 𝓝 p, z ∈ B ↔ c.e z i = 0 := by
  rw [← he] at q
  exact setGerm_eq.mp ((q.germ h hb).trans (axis_zero h c i))

theorem chart_linear (h : IsComplexSpace M.object) (c : Center M p 1)
    (hb : AnalyticSubset M.object B) (hp : p ∈ B) (hl : LinearAt M.object B p) :
    ∃ d : Center M p 1, ∀ᶠ z in 𝓝 p, z ∈ B ↔ d.e z 0 = 0 := by
  obtain ⟨a,q,hn⟩ := hl
  obtain ⟨d,hd⟩ := prescribed_one c ((q.zero_iff hb).mp hp) hn
  exact ⟨d,q.axis h hb d 0 hd⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
