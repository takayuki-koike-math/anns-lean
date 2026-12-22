module

public import ANNS.ChapterIII.DolbeaultScalarAction
public import ANNS.ChapterIII.CartanSerreFinite

/-! # ANNS III.2.120–121. Linear equivalence of the Dolbeault group with II.3.61 over the holomorphic structure sheaf -/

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
set_option maxHeartbeats 720000

namespace Dolbeault
variable (P)

open ANNS.NonnegativeCohomology

open ANNS.ChapterII.Ringed.Descent.Frame

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n) (p : ℕ)

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (ComplexTangent.H s) W)] {Q : Presentation A W s}
variable {P p} (C : P.Encoding Q p)

open AnalyticGeometry AnalyticGeometry.CartanSerre Oka.Transfer Oka.Grauert.Serre

variable (q : ℕ)
def linearAdditive :
    let _ := complexModule A.object.scalar Q.sheaf q
    Dol P p q ≃ₗ[ℂ] ((SheafOfModules.toSheaf _).obj Q.sheaf).H q := by
  let _ := complexModule A.object.scalar Q.sheaf q
  refine {additiveComparison b C q with map_smul' := ?_}
  intro z t
  let φ := (additiveIso b C).inv
  change Sheaf.H.map φ q (Underlying.compare (coeff P b p) q ((ordinaryA P b p q).symm (z • t))) =
    Sheaf.H.map (mult Q.sheaf (A.object.scalar z)) q
      (Sheaf.H.map φ q (Underlying.compare (coeff P b p) q ((ordinaryA P b p q).symm t)))
  rw [map_smul]
  let v := (ordinaryA P b p q).symm t
  let w : (Underlying.D (LocalDeRham.Coeff (TopCat.of X)) q).obj (coeff P b p) := v
  change Sheaf.H.map φ q (Underlying.compare (coeff P b p) q
    ((LocalDeRham.scalars (TopCat.of X) z) • w)) = _
  rw [compare_smul,← Sheaf.H.map_comp_apply,← Sheaf.H.map_comp_apply,scalar_action_inv]

def sheafComparison :
    let _ := scalarModule Q.sheaf A.object.scalar q
    Dol P p q ≃ₗ[ℂ] (Underlying.D _ q).obj Q.sheaf :=
  let _ := scalarModule Q.sheaf A.object.scalar q
  let _ := complexModule A.object.scalar Q.sheaf q
  (linearAdditive b C q).trans (linearComparison Q.sheaf A.object.scalar q).symm

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
