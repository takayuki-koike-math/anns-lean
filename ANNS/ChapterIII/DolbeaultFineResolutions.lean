module

public import ANNS.ChapterIII.DolbeaultDiagrams
public import ANNS.ChapterII.LocalDRSections

/-! # ANNS III.2.114. The smooth and current fine resolutions with the same augmentation -/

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

open ANNS.ChapterII.FunctionRegularity
variable (b : A.Pure n) (p : ℕ)

def comparison :
    letI := b.charted
    (diagramA P b p).Morphism (diagramK P b p) := by
  letI := b.charted
  exact ⟨includeAK P p,fun _ _ s ↦ P.embedForm_dbar s⟩

theorem identifies :
    letI := b.charted
    (comparison P b p).Identifies := by
  let := b.charted
  exact ⟨fun U _ _ _ _ he ↦ P.embedForm_injective U p 0 he,
    fun _ s h ↦ (P.current_kernel_zero (p := p) s h).exists⟩

variable [T2Space X] [SigmaCompactSpace X]

theorem fineA (q : ℕ) :
    letI := b.charted
    letI := b.real ∞
    IsFine (Coeff (TopCat.of X)) (weightA P b p q).term := by
  let := b.charted
  let := b.real ∞
  exact (weightA P b p q).fine

theorem fineK (q : ℕ) :
    letI := b.charted
    letI := b.real ∞
    IsFine (Coeff (TopCat.of X)) (weightK P b p q).term := by
  let := b.charted
  let := b.real ∞
  exact (weightK P b p q).fine

theorem resolutionA :
    letI := b.charted
    letI := b.real ∞
    LocalResolution (Coeff (TopCat.of X)) (localToSmooth 𝓘(ℝ,H n) (TopCat.of X) ⊤)
      (diagramA P b p).K (diagramA P b p).ι := by
  let := b.charted
  let := b.real ∞
  exact (diagramA P b p).resolution (primitivesA P b p)

theorem resolutionK :
    letI := b.charted
    letI := b.real ∞
    LocalResolution (Coeff (TopCat.of X)) (localToSmooth 𝓘(ℝ,H n) (TopCat.of X) ⊤)
      (diagramK P b p).K (comparison P b p).aug := by
  let := b.charted
  let := b.real ∞
  exact (comparison P b p).resolution (identifies P b p) (primitivesK P b p)

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
