module

public import ANNS.ChapterIII.DolbeaultWeights

/-! # ANNS III.2.114. Local primitives for the two complexes with smooth module terms -/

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

variable (b : A.Pure n) (p : ℕ)

def diagramA :
    letI := b.charted
    LocalDeRham.Diagram (H n) (TopCat.of X) := by
  letI := b.charted
  exact ⟨Aforms P p,weightA P b p,dA P p,fun _ _ s ↦ P.dbar_square s⟩

def diagramK :
    letI := b.charted
    LocalDeRham.Diagram (H n) (TopCat.of X) := by
  letI := b.charted
  exact ⟨Kforms P p,weightK P b p,dK P p,fun _ _ s ↦ P.currentDbar_square s⟩

theorem primitivesA :
    letI := b.charted
    (diagramA P b p).Primitives := by
  let := b.charted
  intro q U x hx s h
  obtain ⟨V,hv,i,solve⟩ := P.lemma_2_114_smooth hx
  obtain ⟨v,hv'⟩ := solve (p := p) (q := q) s h
  exact ⟨V,hv,i,v,hv'⟩

theorem primitivesK :
    letI := b.charted
    (diagramK P b p).Primitives := by
  let := b.charted
  intro q U x hx s h
  obtain ⟨V,hv,i,solve⟩ := P.lemma_2_114 hx
  obtain ⟨v,hv'⟩ := solve (p := p) (q := q) s h
  exact ⟨V,hv,i,v,hv'⟩

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
