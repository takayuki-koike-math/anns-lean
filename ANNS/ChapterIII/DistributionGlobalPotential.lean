module

public import ANNS.ChapterIII.DistributionScalarPartial

/-! # ANNS III.2.118. The global ∂∂̄ lemma for distribution forms -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

open ANNS.NonnegativeCohomology

namespace ScalarForms

namespace Distribution

theorem exact_hessian (f : Sections A U 0 0) : Exact (hessian f) := by
  apply (exact_iff _).mpr
  exact ⟨0,anti f,map_zero _,(line A).currentDbar_square f,by rw [map_zero]; exact (zero_add (hol (anti f))).symm⟩

theorem real_of_potential {w : Sections A U 1 1} (h : bar w = w)
    (e : ∃ f, w = hessian f) :
    ∃ u : Sections A U 0 0, bar u = u ∧ w = Complex.I • hessian u := by
  obtain ⟨f,rfl⟩ := e
  exact ⟨_,Potentials.real_potential hessian bar bar f (involution f) (hessian_bar f) h⟩

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n) (h : Vanishes A)

include b h in
theorem lemma_2_118 {w : Sections A ⊤ 1 1} (hw : Exact w) :
    ∃ f : Sections A ⊤ 0 0, w = hessian f := by
  obtain ⟨u,v,hu,hv,e⟩ := (exact_iff w).mp hw
  have hh : anti (bar u) = 0 := by rw [anti_bar,hu,map_zero]
  refine Potentials.mixed hol anti anti hol bar bar cross ?_
    (solve_distribution b h (bar u) hh) (solve_distribution b h v hv) e
  intro f y he
  rw [hol_bar,he,involution]

include b h in
theorem lemma_2_118_real {w : Sections A ⊤ 1 1} (hw : Exact w) (hr : bar w = w) :
    ∃ u : Sections A ⊤ 0 0, bar u = u ∧ w = Complex.I • hessian u :=
  real_of_potential hr (lemma_2_118 b h hw)

include b h in
theorem exact_iff_hessian (w : Sections A ⊤ 1 1) :
    Exact w ↔ ∃ f : Sections A ⊤ 0 0, w = hessian f :=
  ⟨lemma_2_118 b h,fun ⟨f,e⟩ ↦ e.symm ▸ exact_hessian f⟩

end Distribution

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
