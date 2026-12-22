module

public import ANNS.ChapterIII.DolbeaultScalarComparison
public import ANNS.ChapterIII.ComplexModels
public import ANNS.ChapterIII.DolbeaultTopologicalIdentity

/-! # ANNS III.2.120–121. Finite-dimensional Hausdorff cohomology and closed ranges for the Dolbeault complex on compact manifolds -/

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

variable [CompactSpace X]
include b C in
theorem finiteDol (q : ℕ) : FiniteDimensional ℂ (Dol P p q) := by
  let := b.charted
  have := ChartedSpace.secondCountable_of_sigmaCompact (ComplexTangent.H n) X
  have : CompactSpace A.object.space := inferInstanceAs (CompactSpace X)
  let _ := scalarModule Q.sheaf A.object.scalar q
  have : FiniteDimensional ℂ ((Underlying.D _ q).obj Q.sheaf) :=
    CartanSerre.finite (example_2_31_i A.manifold) Q.coherent q
  exact Module.Finite.equiv (sheafComparison b C q).symm

variable (D : FormTopology.Cover P) (q : ℕ)

include b C in
theorem finiteTop : FiniteDimensional ℂ (D.topDol p q) := by
  have := finiteDol b C q
  exact Module.Finite.equiv (D.algebraic p q).symm

include b C in
theorem hausdorffTop : T2Space (D.topDol p q) := by
  have := finiteTop b C D q
  exact D.finite_hausdorff p q

include b C in
theorem closedRange :
    IsClosed ((D.differential p q).range : Set (D.Global p (q+1))) :=
  (D.hausdorff_succ p q).mp (hausdorffTop b C D (q+1))

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
