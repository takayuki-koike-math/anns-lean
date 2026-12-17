module

public import ANNS.ChapterIII.SmoothComplexSlice
public import ANNS.ChapterIII.AtlasLinearMaps
public import ANNS.ChapterIII.ManifoldAnalyticSet

/-! # ANNS Mini-Exercise III.2.8(i). The submanifold as an analytic subset -/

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

open Atlas Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

open Coherence
namespace Slice.Frame

variable (a : Slice.Frame A p m r)

abbrev domain : Opens X := ⟨a.e.source,a.e.open_source⟩

def equation (i : Fin r) : A.Ring a.domain :=
  A.ofGood _ (fun x ↦ last m r (a.e x) i) fun _ hx ↦
    (good_pi.mp ((good_chart a.admitted hx).postcomp ((last m r).analyticAt _))) i

theorem equations_iff (x : a.domain) :
    x.val ∈ S ↔ ∀ i, A.oka.ev x (a.equation i) = 0 := by
  rw [a.locus x.val x.property]
  exact ⟨fun e i ↦ congrFun e i,fun h ↦ funext h⟩

def generator (i : Fin r) : Sec (A.vanish S) a.domain :=
  ⟨a.equation i,fun x hx ↦ (a.equations_iff x).mp hx i⟩

end Slice.Frame

namespace IsSubmanifold

variable (h : IsSubmanifold A S)

include h in
theorem analytic : A.AnalyticSubset S := by
  intro x
  by_cases hx : x ∈ S
  · let a := h.frame ⟨x,hx⟩
    exact ⟨a.domain,a.mem,_,a.equation,a.equations_iff⟩
  · let U : Opens X := ⟨Sᶜ,h.closed.isOpen_compl⟩
    refine ⟨U,hx,1,fun _ ↦ 1,fun y ↦ ⟨fun hy ↦ (y.property hy).elim,fun ht ↦ ?_⟩⟩
    exact (one_ne_zero ((map_one (A.oka.ev y)).symm.trans (ht 0))).elim

include h in
theorem ideal_coherent : Coherent (A.vanish S) := coherent_ideal h.analytic

include h in
theorem quotient_coherent : Coherent (cokernel (A.ideal S).ι) := coherent_quotient h.analytic

end IsSubmanifold


theorem mini_exercise_2_8_i
    (h : IsSubmanifold A S) : Coherence.Coherent (A.vanish S) := h.ideal_coherent

end ANNS.ChapterIII.ComplexGeometry
