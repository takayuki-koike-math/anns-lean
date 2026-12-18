module

public import ANNS.ChapterIII.PolarNull
public import ANNS.ChapterIII.PolarEquations

/-! # ANNS III.2.93. Analytic subsets are locally complete pluripolar exactly when they contain no component. -/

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
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open MeasureTheory

variable {E L T : Set X} {φ ψ : X → WithBot ℝ}

theorem analytic_polar (he : A.AnalyticSubset E)
    (hn : ∀ x, ∃ y ∈ connectedComponent x, y ∉ E) : A.LocallyCompletePluripolar E := by
  intro x
  obtain ⟨W,p,ho,hc,hy,hp,ht⟩ := analytic_potential he x
  refine ⟨W,p,ho,hc,hy,hp,?_,ht⟩
  by_contra! h
  have hx : x ∈ interior E := mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (ho.mem_nhds hy) (fun z hz ↦ (ht z hz).mpr (h z hz)))
  have hs : connectedComponent x ⊆ interior E :=
    isPreconnected_connectedComponent.subset_of_closure_inter_subset isOpen_interior
      ⟨x,mem_connectedComponent,hx⟩
      (fun _ hz ↦ (analytic_interior_closed he).closure_subset hz.1)
  obtain ⟨z,hz,hne⟩ := hn x
  exact hne (interior_subset (hs hz))

theorem analytic_pluripolar_iff (he : A.AnalyticSubset E) :
    (A.LocallyCompletePluripolar E ↔ A.Pluripolar E) ∧
    (A.Pluripolar E ↔ ∀ x, ∃ y ∈ connectedComponent x, y ∉ E) :=
  ⟨⟨LocallyCompletePluripolar.pluripolar,fun h ↦ analytic_polar he h.no_component⟩,
    ⟨Pluripolar.no_component,fun h ↦ (analytic_polar he h).pluripolar⟩⟩

theorem definition_2_93 :
    A.Pluripolar E ↔ ∀ x : X,∃ (V : Set X) (p : X → WithBot ℝ), IsOpen V ∧ x ∈ V ∧
      A.PshOn p V ∧ NontrivialComponents V p ∧ ∀ y ∈ V, y ∈ E → p y = ⊥ := by
  constructor
  · intro h x
    obtain ⟨V,p,ho,hc,hx,hp,hn,ht⟩ := h x
    exact ⟨V,p,ho,hx,hp,nontrivial_of_connected hc.isPreconnected hn,ht⟩
  intro h x
  obtain ⟨V,p,ho,hx,hp,hn,ht⟩ := h x
  obtain ⟨W,hW,hc,hy,hs⟩ := A.connected_nhds (ho.mem_nhds hx)
  exact ⟨W,p,hW,hc,hy,fun _ hz ↦ hp _ (hs hz),finite_window hp ho hn hx
    (hW.mem_nhds hy),fun _ hz ↦ ht _ (hs hz)⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
