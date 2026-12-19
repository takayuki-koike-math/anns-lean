module

public import ANNS.ChapterIII.DolbeaultIsomorphism
public import ANNS.ChapterIII.CartanCohomology
public import ANNS.ChapterIII.BundleCoherence

/-! # ANNS III.2.117. Comparison with the module sheaf in II.3.61 and Cartan B -/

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

abbrev additiveSheaf (P : Presentation A V r) (b : A.Pure n) (p : ℕ) :=
  (SheafOfModules.toSheaf (LocalDeRham.Coeff (TopCat.of X))).obj (coeff P b p)

def additiveIso :
    (SheafOfModules.toSheaf _).obj Q.sheaf ≅ additiveSheaf P b p := by
  refine (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun U ↦ AddEquiv.toAddCommGrpIso
      ((Q.fromSheaf U.unop).trans (encode b C U.unop).toAddEquiv)) ?_)
  intro U T f
  apply ConcreteCategory.hom_ext
  exact fun u ↦ encode_natural b C f.unop.le (Q.fromSheaf _ u)

def additiveComparison (q : ℕ) :
    Dol P p q ≃+ ((SheafOfModules.toSheaf _).obj Q.sheaf).H q := by
  let e : ((LocalDeRham.H (TopCat.of X) q).obj (coeff P b p)) ≃+
      (additiveSheaf P b p).H q :=
    Underlying.compare (X := TopCat.of X) (coeff P b p) q
  let t := (Sheaf.functorH.{0} _ q).mapIso (additiveIso b C).symm
  exact (ordinaryA P b p q).symm.toAddEquiv.trans (e.trans
    (AddEquiv.ofBijective t.hom.hom ((ConcreteCategory.isIso_iff_bijective t.hom).mp inferInstance)))

include b C in
theorem vanishing (hv : Cartan.PositiveVanishing Q.sheaf) (q : ℕ) :
    Subsingleton (Dol P p (q+1)) := by
  have := (Cartan.vanishing_iff Q.sheaf (q+1)).mp (hv (q+1) (Nat.succ_pos q))
  exact (additiveComparison b C (q+1)).injective.subsingleton

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
