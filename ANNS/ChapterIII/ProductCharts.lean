module

public import ANNS.ChapterIII.ComplexCharts

/-! # ANNS III.2.3(iv). Product charts, projections and the pairing map -/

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

namespace Chart

variable {a : Chart X} {b : Chart Y} {c : Chart Z} {x : X} {y : Y} {z : Z}

def flatten (m n : ℕ) : (H m × H n) ≃L[ℂ] H (m+n) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [H,Module.finrank_prod])

def prod (a : Chart X) (b : Chart Y) : Chart (X × Y) :=
  ⟨a.dim+b.dim,(a.e.prod b.e).transHomeomorph (flatten a.dim b.dim).toHomeomorph⟩

theorem mem_prod : (x,y) ∈ (a.prod b).e.source ↔ x ∈ a.e.source ∧ y ∈ b.e.source := Iff.rfl

theorem RegularAt.pair {f : Z → X} {g : Z → Y}
    (hf : RegularAt c a f z) (hg : RegularAt c b g z) :
    RegularAt c (a.prod b) (fun w ↦ (f w,g w)) z :=
  ⟨hf.1.prodMk hg.1,((flatten a.dim b.dim).analyticAt _).comp (hf.2.prod hg.2)⟩

theorem fst (hx : x ∈ a.e.source) (b : Chart Y) :
    RegularAt (a.prod b) a Prod.fst (x,y) := by
  let g := flatten a.dim b.dim
  let u := (ContinuousLinearMap.fst ℂ (H a.dim) (H b.dim)).comp g.symm.toContinuousLinearMap
  have h : AnalyticAt ℂ (coord a a id) (u ((a.prod b).e (x,y))) := by
    change AnalyticAt ℂ _ (g.symm (g (a.e x,b.e y))).1
    rw [g.symm_apply_apply]
    exact (identity hx).2
  exact ⟨continuousAt_fst,h.comp (u.analyticAt _)⟩

theorem snd (hy : y ∈ b.e.source) (a : Chart X) :
    RegularAt (a.prod b) b Prod.snd (x,y) := by
  let g := flatten a.dim b.dim
  let u := (ContinuousLinearMap.snd ℂ (H a.dim) (H b.dim)).comp g.symm.toContinuousLinearMap
  have h : AnalyticAt ℂ (coord b b id) (u ((a.prod b).e (x,y))) := by
    change AnalyticAt ℂ _ (g.symm (g (a.e x,b.e y))).2
    rw [g.symm_apply_apply]
    exact (identity hy).2
  exact ⟨continuousAt_snd,h.comp (u.analyticAt _)⟩

theorem product_change {a' : Chart X} {b' : Chart Y}
    (ha : RegularAt a a' id x) (hb : RegularAt b b' id y)
    (hx : x ∈ a.e.source) (hy : y ∈ b.e.source) :
    RegularAt (a.prod b) (a'.prod b') id (x,y) :=
  (ha.comp (fst hx b) (mem_prod.mpr ⟨hx,hy⟩) hx).pair
    (hb.comp (snd hy a) (mem_prod.mpr ⟨hx,hy⟩) hy)

end Chart

end ANNS.ChapterIII.ComplexGeometry
