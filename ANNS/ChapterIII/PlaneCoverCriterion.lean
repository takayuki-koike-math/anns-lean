module

public import ANNS.ChapterIII.PlaneCoverEntire

/-! # ANNS III.2, p. 515. Genus one and higher genus without a supplied covering map. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation


open Function
open Metric
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {p : ℂ → X} {z w : ℂ} {A : Atlas X}

open ANNS ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Elliptic

namespace PlaneCover

variable {q : ℂ → Y} {B : Atlas Y} {u v : ℂ}

open Tangent AnalyticGeometry.CurveIndex Uniformization

variable [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
  (b : A.Pure 1)

include b in
theorem marked_iff : genus A = 1 ↔ MarkedElliptic A := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨p,hp,_,ha⟩ := plane_of_genus_one b x h
    let k := periodic_of_plane hp ha
    let _ : DiscreteTopology k.lattice := k.discrete
    have hl : Submodule.span ℝ (k.periods : Set ℂ) = ⊤ := k.isLattice.1
    obtain ⟨_,τ,L,hd,hz,E,_,hn,_⟩ := rank_two hp ha hl
    exact ⟨τ,L,hd,hz,hn,⟨E⟩⟩
  rintro ⟨_,L,hd,hz,_,e⟩
  exact (genus_one_iff_elliptic b).mpr ⟨L,hd,hz,e⟩

include b in
theorem disk_iff : 1 < genus A ↔ Hyperbolic A := by
  constructor
  · intro h
    obtain ⟨Y,t,hc,p,hp⟩ := universal_cover A
    obtain ⟨e⟩ := (Uniformization.lemma_2_178_disk b hp).mp h
    exact ⟨_,hp.comp_homeomorph e.symm.toHomeomorph,change_source hp e.symm⟩
  rintro ⟨p,hp,ha⟩
  have he := Lift.unique A hp.isLocalHomeomorph ha
  let _ : ContractibleSpace disk := by
    have h : (disk : Set ℂ) = ball (0:ℂ) 1 := by
      ext z
      change ‖z‖ < 1 ↔ _
      rw [mem_ball,dist_zero_right]
    change ContractibleSpace ↥(disk : Set ℂ)
    rw [h]
    exact (convex_ball _ _).contractibleSpace ⟨0,mem_ball_self one_pos⟩
  exact genus_gt_one_of_disk b hp ⟨⟨Equiv.refl _,he.2,he.1⟩⟩

include b in
theorem entire_iff : 1 < genus A ↔ EntireRigid A :=
  (disk_iff b).trans (hyperbolic_iff b)

end PlaneCover

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
