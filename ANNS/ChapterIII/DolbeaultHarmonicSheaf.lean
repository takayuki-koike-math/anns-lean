module

public import ANNS.ChapterIII.DolbeaultHarmonicIso

/-! # ANNS III.2.120. The isomorphism with the sheaf groups of II.3.61 and III.2.116 -/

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

open ANNS.ChapterII.Ringed.Descent.Frame

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n) (p : ℕ)

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (ComplexTangent.H s) W)] {Q : Presentation A W s}
variable {P p} (C : P.Encoding Q p)

open AnalyticGeometry AnalyticGeometry.CartanSerre Oka.Transfer Oka.Grauert.Serre

variable [CompactSpace X] {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)

def harmonicSheaf (C : P.Encoding Q p) (q : ℕ) :
    let _ := scalarModule Q.sheaf A.object.scalar q
    Hodge.harmonic g h p q ≃ₗ[ℂ] (Underlying.D _ q).obj Q.sheaf :=
  let _ := scalarModule Q.sheaf A.object.scalar q
  (Hodge.harmonicIso g h p q).trans (sheafComparison b C q)

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
