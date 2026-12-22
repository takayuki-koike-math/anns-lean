module

public import ANNS.ChapterIII.ScalarChernDifferential

/-! # ANNS III.2.125. From scalar d-exactness to a real global potential without cohomology vanishing -/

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

namespace Smooth

variable {b : A.Pure n} (g : Fundamental.Metric b)
set_option maxRecDepth 6800
open Bidegree.WithFrame.Connection


theorem exact_connection {w : Sections A ⊤ 1 1} (hw : Exact w) :
    (line A).asMixed ⊤ 1 1 w ∈ LinearMap.range ((flatLine A).metric.connection.D ⊤) := by
  obtain ⟨u,v,hu,hv,e⟩ := (exact_iff w).mp hw
  refine ⟨(line A).asMixed ⊤ 1 0 u + (line A).asMixed ⊤ 0 1 v,?_⟩
  rw [Hodge.mixed_decomposition,map_add,LinearMap.add_apply,LinearMap.add_apply,
    flat_hol,flat_anti,flat_hol,flat_anti,hu,hv,map_zero,map_zero,zero_add,add_zero,e,map_add]

variable [T2Space X] [CompactSpace X]

theorem flat_potential (hg : g.Kahler) {w : Sections A ⊤ 1 1} (hw : Exact w) :
    ∃ f : Sections A ⊤ 0 0, w = hessian f := by
  obtain ⟨f,hf⟩ := Hodge.typed_potential g (flatLine A) hg (p := 0) (q := 0)
    (v := (line A).asMixed ⊤ 1 1 w) w.property.2 (exact_connection hw)
  refine ⟨f,(line A).asMixed_injective ⊤ 1 1 ?_⟩
  rw [hf,flat_anti,flat_hol]
  rfl

theorem lemma_2_125_real (hg : g.Kahler) {w : Sections A ⊤ 1 1}
    (hw : Exact w) (hr : bar w = w) :
    ∃ f : Sections A ⊤ 0 0, bar f = f ∧ w = Complex.I • hessian f :=
  real_of_potential hr (flat_potential g hg hw)

end Smooth

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
