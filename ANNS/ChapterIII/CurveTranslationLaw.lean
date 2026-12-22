module

public import ANNS.ChapterIII.LocalCurveTranslations

/-! # ANNS III.2.178. The local action law by continuation on two intersecting disks -/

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

theorem agree_near (x y : X) (hw : ‖w‖ < S.r) (hs : ‖w+z‖ < S.r)
    (he : S.move w y = S.move (w+z) x) :
    ∀ᶠ t in 𝓝 w,S.move t y = S.move (t+z) x := by
  let v := S.u (S.move w y)
  have hu : S.move w y ∈ v.c.source := S.center _
  have hv : S.move (w+z) x ∈ v.c.source := he ▸ hu
  have hc : ContinuousAt (fun t : ℂ => t+z) w := continuousAt_id.add_const _
  filter_upwards [S.translated y hw v hu,hc.eventually (S.translated x hs v hv)]
    with t ht ht'
  apply v.c.injOn ht.1 ht'.1
  rw [ht.2,ht'.2,he,add_sub_add_right_eq_sub]

theorem move_add [T2Space X] (x : X) (hw : ‖w‖ < S.r) (hz : ‖z‖ < S.r)
    (hs : ‖w+z‖ < S.r) : S.move (w+z) x = S.move w (S.move z x) := by
  let D := ball (0:ℂ) S.r ∩ ball (-z) S.r
  have hD (t : ℂ) : t ∈ D ↔ ‖t‖ < S.r ∧ ‖t+z‖ < S.r := by
    simp only [D,mem_inter_iff,mem_ball,dist_eq_norm,sub_neg_eq_add,sub_zero]
  let _ : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  let y := S.move z x
  let F (t : D) := S.move t.val y
  let G (t : D) := S.move (t.val+z) x
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun t =>
    (S.move_cont y ((hD _).mp t.property).1).comp continuousAt_subtypeVal
  have hg : Continuous G := continuous_iff_continuousAt.mpr fun t =>
    (S.move_cont x ((hD _).mp t.property).2).comp (f:=fun r : D => r.val+z)
      (continuousAt_subtypeVal.add_const z)
  have ho : IsOpen {t | F t = G t} := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨h,h'⟩ := (hD _).mp t.property
    exact (continuousAt_subtypeVal (x:=t)).eventually (S.agree_near x y h h' ht)
  have h : IsClopen {t | F t = G t} := ⟨isClosed_eq hf hg,ho⟩
  have h₀ : (0 : ℂ) ∈ D := (hD _).mpr (by simpa only [norm_zero,zero_add] using And.intro S.pos hz)
  have he : F ⟨0,h₀⟩ = G ⟨0,h₀⟩ := by simp only [F,G,y,zero_add,S.move_zero]
  exact Eq.symm (show (⟨w,(hD _).mpr ⟨hw,hs⟩⟩ : D) ∈ {t | F t = G t} from
    (h.eq_univ ⟨_,he⟩).symm ▸ mem_univ _)

end System

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
