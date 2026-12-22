module

public import ANNS.ChapterIII.CurveOrbitChart

/-! # ANNS III.2.178. A transitive local biholomorphism on a connected curve -/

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

variable {A : Atlas X} {b : A.Pure 1} (e : (Tangent.canonical b).data.Frame ⊤)

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open ANNS.ChapterIII.Hypersurface (plane)
open Function
variable {i j x : X} {f : X → ℂ} {z : ℂ}


open Metric

namespace System

variable {e} (S : System e) {w a : ℂ}

variable [T2Space X]

theorem orbit_open (x : X) : IsOpenMap (S.orbit x) := by
  apply isOpenMap_iff_nhds_le.mpr
  intro z u hu
  have h : Tendsto (S.sectionAt x z) (𝓝 (S.orbit x z)) (𝓝 z) := by
    simpa only [ContinuousAt,section_center] using (S.section_regular x z).1
  filter_upwards [h.eventually (show ∀ᶠ a in 𝓝 z, S.orbit x a ∈ u from hu),
      S.section_right x z] with y hy he
  exact he ▸ hy

theorem orbit_surjective [PreconnectedSpace X] (x : X) : Surjective (S.orbit x) := by
  have hc : IsClopen (range (S.orbit x)) := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_),(S.orbit_open x).isOpen_range⟩
    intro y hy
    apply mem_of_superset ((S.orbit_open y).isOpen_range.mem_nhds ⟨0,S.orbit_zero y⟩)
    rintro _ ⟨z,rfl⟩ ⟨w,hw⟩
    apply hy
    use -z + w
    rw [S.orbit_add,hw,← S.orbit_add,neg_add_cancel,S.orbit_zero]
  exact range_eq_univ.mp (hc.eq_univ (range_nonempty _))

theorem orbit_quotient [PreconnectedSpace X] (x : X) :
    Topology.IsQuotientMap (S.orbit x) :=
  (S.orbit_open x).isQuotientMap (S.orbit_continuous x) (S.orbit_surjective x)

theorem local_biholo (x : X) (h : IsLocalHomeomorph (S.orbit x)) :
    Lift.LocalBiholo A h line := by
  refine ⟨S.orbit_regular x,fun z => (S.section_regular x z).congr ?_⟩
  have hs := (S.section_regular x z).1
  rw [ContinuousAt,S.section_center] at hs
  filter_upwards [hs.eventually ((h.localInverseAt z).open_target.eventually_mem
    h.self_mem_localInverseAt_target),S.section_right x z] with y hy he
  have hm := (h.localInverseAt z).right_inv hy
  rw [h.localInverseAt_symm,he] at hm
  exact hm.symm

end System

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
