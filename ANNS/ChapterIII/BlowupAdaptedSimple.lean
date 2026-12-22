module

public import ANNS.ChapterIII.BlowupAdaptedComponent

/-! # ANNS III.2.71–72. Smooth hypersurfaces have simple normal crossings -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1720000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Adapted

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

attribute [local instance] Form.immersion

theorem normal_at (h : IsComplexManifold R) (hz : Smooth R Z)
    (hx : x ∈ Z) (hd : Codimension.atPoint R Z x = 1) : NormalAt R Z x := by
  obtain ⟨m,hm⟩ := hz.2 x hx
  have t := codimension h hz hm
  rw [hd] at t
  obtain ⟨a⟩ := t
  let i := Fin.natAdd m (0 : Fin 1)
  refine ⟨⟨m+1,a.domain,a.map,a.immersion,a.center,a.here⟩,
    {i},Finset.singleton_nonempty _,?_⟩
  apply Eventually.of_forall
  intro q
  change a.map.val.base q ∈ Z ↔ ∃ j ∈ ({i} : Finset (Fin (m+1))), q.val j = a.center.val j
  rw [a.equation,a.zero]
  simp only [Finset.mem_singleton,exists_eq_left,funext_iff,Fin.forall_fin_one]
  rfl

theorem smooth_simple (h : IsComplexManifold R) (hz : Smooth R Z)
    (hd : PureCodim R Z 1) : Simple R Z :=
  ⟨⟨⟨h,hz.1,hd⟩,fun p hp => normal_at h hz hp (hd p hp)⟩,
    fun _ hb => (component h hz hd hb).2⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Adapted
