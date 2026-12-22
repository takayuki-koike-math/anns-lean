module

public import ANNS.ChapterIII.GrauertLevelChart

/-! # ANNS III.2.190. Levi flatness and a real-analytic equation in every admitted chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1720000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}
open Hypersurface Defining LeviLeaf Plurisubharmonic.Chain Jet
variable {z : H 2} {x : T}

theorem transfer_level {e : OpenPartialHomeomorph T (H 2)} {y : H 2}
    (h : (torusAtlas θ).Admits ⟨2,e⟩) (j : y ∈ hypersurface e (level c)) :
    ∃ g : H 2 → ℝ, Defines (hypersurface e (level c)) ⊤ g y ∧
      AnalyticAt ℝ g y ∧ FlatAt g y ∧ ∃ f : H 2 → ℂ, AnalyticAt ℂ f y ∧
        ∀ w, g w = (f w).re := by
  obtain ⟨p,k,v⟩ := lift_level θ j.2
  let u := (cover θ).liftChart p
  let F := e.symm.trans u
  have m : e.symm y ∈ u.source := v ▸ source θ p
  have t : y ∈ F.source := ⟨j.1,m⟩
  have r : F y = p := by
    change u (e.symm y) = p
    rw [← v]
    exact apply_projection θ p
  have b := Atlas.Pure.transition h (admitted θ p)
  have f : AnalyticAt ℂ F y := b.forward y t
  have q : Defines (hypersurface u (level c)) 2 (cut c) (F y) := by
    rw [r];exact smooth_defines (level_equation θ k)
  have g : AnalyticAt ℝ (cut c ∘ F) y := (cut_analytic c (F y)).comp f.restrictScalars
  have l : Defines (F.source ∩ F ⁻¹' hypersurface u (level c)) 2 (cut c ∘ F) y :=
    defining_pull q b t
  refine ⟨cut c ∘ F,⟨j,?_,?_,l.regular⟩,g,?_,?_⟩
  · exact g.eventually_analyticAt.mono fun _ hx => hx.contDiffAt
  · filter_upwards [F.open_source.eventually_mem t,l.zeroSet] with w hw hw'
    have hw₁ : e.symm w ∈ u.source := hw.2
    change (w ∈ e.target ∧ e.symm w ∈ level c) ↔ _
    rw [← hw']
    change _ ↔ w ∈ F.source ∧ u (e.symm w) ∈ u.target ∧ u.symm (u (e.symm w)) ∈ level c
    rw [u.left_inv hw₁,and_iff_right (u.map_source hw₁),and_iff_right hw,
      and_iff_right (show w ∈ e.target from hw.1)]
  · exact (flatAt_pull (cut_analytic c (F y)).contDiffAt b t).mpr (cut_flat c _)
  · let L : H 2 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
    refine ⟨fun w => L (F w) - c,((L.analyticAt _).comp f).sub analyticAt_const,?_⟩
    intro w
    rw [Complex.sub_re,Complex.ofReal_re]
    rfl

theorem in_chart (θ c : ℝ) (e : Chart T) (h : (torusAtlas θ).Admits e)
    (y : H e.dim) (j : y ∈ hypersurface e.e (level c)) :
    ∃ g : H e.dim → ℝ, Defines (hypersurface e.e (level c)) ⊤ g y ∧
      AnalyticAt ℝ g y ∧ FlatAt g y ∧ ∃ f : H e.dim → ℂ, AnalyticAt ℂ f y ∧
        ∀ w, g w = (f w).re := by
  obtain ⟨n,e⟩ := e
  have k : 2 = n := Atlas.dim_eq h (e.map_target j.1)
  subst n
  exact transfer_level h j

theorem level_smooth (θ c : ℝ) : SmoothHypersurface (torusAtlas θ) (level c) := by
  intro e h y j
  obtain ⟨g,hg,_⟩ := in_chart θ c e h y j
  exact ⟨g,hg⟩

theorem level_flat (θ c : ℝ) : LeviLeaf.Flat (torusAtlas θ) (level c) := by
  intro e h y j
  obtain ⟨g,hg,_,i,_⟩ := in_chart θ c e h y j
  exact ⟨g,smooth_defines hg,i⟩

end ANNS.ChapterIII.GrauertTorus
