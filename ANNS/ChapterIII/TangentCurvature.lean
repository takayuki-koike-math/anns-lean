module

public import ANNS.ChapterIII.FiberCocycle
public import ANNS.ChapterIII.PureCharts

/-! # ANNS III.2.20. Intrinsic evaluation on the real tangent spaces of the underlying manifold. -/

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

open Bidegree.WithFrame.Connection

namespace Metric

variable {P} (h : P.Metric)

variable (g : A.Pure n)

def center (P : Presentation A V r) (g : A.Pure n) (x : X) : P.Inside ⊤ :=
  ⟨P.display ⟨n,g.coord x⟩ (g.admitted x) (P.localFrame (P.cover x).choose),le_top⟩

theorem center_mem (P : Presentation A V r) (g : A.Pure n) (x : X) :
    x ∈ (center P g x).val.base := ⟨g.mem x,(P.cover x).choose_spec⟩

/-- i Θ evaluated on two actual real tangent vectors. -/
def onTangent (x : X) :
    letI := g.charted
    TangentSpace 𝓘(ℝ,H n) x → TangentSpace 𝓘(ℝ,H n) x → Module.End ℂ (V x) :=
  letI := g.charted
  fun u v ↦ h.atFiber (center P g x) x (center_mem P g x)
    (tangentSpaceCastModel 𝓘(ℝ,H n) x u) (tangentSpaceCastModel 𝓘(ℝ,H n) x v)

theorem tangent_hermitian (x : X) :
    letI := g.charted
    ∀ u v : TangentSpace 𝓘(ℝ,H n) x, ∀ s t : V x,
      h.form x (h.onTangent g x u v s) t = h.form x s (h.onTangent g x u v t) :=
  letI := g.charted
  fun u v s t ↦ h.atFiber_hermitian (center P g x) x (center_mem P g x)
    (tangentSpaceCastModel 𝓘(ℝ,H n) x u) (tangentSpaceCastModel 𝓘(ℝ,H n) x v) s t

theorem tangent_in_display (x : X) (b : P.Display) (hx : x ∈ b.base) :
    letI := g.charted
    let L := fderiv ℝ (b.e ∘ (g.coord x).symm) (g.coord x x)
    ∀ u v : TangentSpace 𝓘(ℝ,H n) x, h.onTangent g x u v =
      h.atFiber ⟨b,le_top⟩ x hx (L (tangentSpaceCastModel 𝓘(ℝ,H n) x u))
        (L (tangentSpaceCastModel 𝓘(ℝ,H n) x v)) :=
  letI := g.charted
  fun u v ↦ h.atFiber_overlap (center P g x) ⟨b,le_top⟩ x (center_mem P g x) hx
    (tangentSpaceCastModel 𝓘(ℝ,H n) x u) (tangentSpaceCastModel 𝓘(ℝ,H n) x v)

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
