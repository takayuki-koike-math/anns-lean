module

public import ANNS.ChapterIII.FiberCoordinateSeries
public import ANNS.ChapterIII.FiberPowerFactor
public import ANNS.ChapterIII.FiberPowerPullback

/-! # ANNS III.2.209 (246). Descent of each periodic Laurent coordinate through the power map, including its branch point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Overlap

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
open ComplexGeometry.AnalyticGeometry
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
variable (S : IsComplexSpace B.object) {i j : I} {m : ℕ}
variable (r : Radial A) (q : Radial D)
variable (f : Cocycle B a A F₁) (t : Normalized a m)
variable {R : ℝ}
variable (d : Scalar.cycles B S U →ₗ[ℂ] ℂ)
variable (c : let _ := Scalar.cycleTopology B S U; Continuous d)

open Kazama

include c in
theorem coordinate_function [CompactSpace X] [T2Space X] [Nonempty X]
    (hu : iSup U = ⊤) (hm : 0 < m) :
    ∃ ψ : Space (powerImage A hm), ∀ n : ℤ,
      expand A (Kazama.extend (values A (powerPull A hm ψ))) n = d (selected S r f t n) := by
  obtain ⟨g,hg,k⟩ := coordinate_series S r f t d c hu
  obtain ⟨q,hq,H⟩ := Laurent.descend hm hg (by
    intro w hw z hz e
    refine (k w hw).unique ((k z hz).congr_fun ?_)
    intro n
    by_cases hn : (m:ℤ) ∣ n
    · rw [powers_equal e hn]
    simp only [selected_off S r f t hn,map_zero,zero_mul])
  let ψ := Kazama.element hq
  have v : SeriesOn (baseRadius A) (Kazama.extend (values A (powerPull A hm ψ)))
      (fun n => d (selected S r f t n)) := by
    intro z hz
    have ha := r.circle r.base hz
    rw [Kazama.extend_eq _ ha,powerPull_eval]
    change HasSum _ (q (z^m))
    rw [H z ha]
    exact k z ha
  exact ⟨ψ,v.recover r.base.1⟩

end ANNS.ChapterIII.FiberExpansion.Overlap
