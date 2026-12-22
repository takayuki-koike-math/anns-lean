module

public import ANNS.ChapterIII.CechKappaTransport

/-! # ANNS III.2.161, (218). Identification in the underlying derived functor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace DolbeaultTopology

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000


open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open CartanSerre (scalarModule cohomology)
open FormTopology
variable {E : Object A r} {F : Object A s}
variable (b : A.Pure n) (C : E.data.Encoding F.data p) (D : Cover E.data)
variable (h : IsComplexSpace A.object) (q : ℕ)

open Bidegree
open Oka.Transfer
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
variable {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X} {W T : Opens X}

open ANNS.ChapterIII.CechLadder
attribute [local instance] topologySec scalarSec
variable [AddCommGroup Y] [Module ℂ Y]

open LocalDeRham
variable {i j : ℕ}
set_option maxHeartbeats 3250000

variable [T2Space X] [SigmaCompactSpace X]
attribute [local instance] ANNS.ChapterII.sections_additive ANNS.ChapterII.OrderedCech.has_ext

attribute [local instance] zUniform zScalar
open ANNS.ChapterIII.DolbeaultQuotient
variable (ρ : Refinement (X:=TopCat.of X) U V)

open Oka.Grauert.Serre CartanSerre
open ANNS.ChapterII.Underlying
variable (u : Leray (ab F) U) (v : iSup V = ⊤)

theorem compare_ordinary (z : ZC h F U q) :
    classC h q u z = sheafComparison b C q (ordinaryA E.data b p q
      (CechSign.via v (coeff E.data b p) q
        (cl _ (encoded_closed b C h q _ (refined_closed h q ρ z))))) := by
  let _ := scalarModule F.sheaf A.object.scalar q
  let _ := complexModule A.object.scalar F.sheaf q
  let a := refinedFamily h q ρ z
  let hz := encoded_closed b C h q _ (refined_closed h q ρ z)
  let w := CechSign.via v (coeff E.data b p) q (cl _ hz)
  apply (compare F.sheaf q).injective
  refine (classC_refine h q ρ u v z).trans (Eq.symm ?_)
  refine ((linearComparison F.sheaf A.object.scalar q).apply_symm_apply
    (linearAdditive b C q (ordinaryA E.data b p q w))).trans ?_
  change Underlying.via (coeff E.data b p) (additiveIso b C).symm q
    ((ordinaryA E.data b p q).symm (ordinaryA E.data b p q w)) = _
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg (Underlying.via (coeff E.data b p) (additiveIso b C).symm q)
    (show w = (Underlying.via (coeff E.data b p) (additiveIso b C).symm q).symm
        (kappa (ab F) q v (cl a (refined_closed h q ρ z))) from
      (congrArg (CechSign.via v _ q)
        (cl_cm (additiveIso b C).hom a (refined_closed h q ρ z)).symm).trans
      (CechSign.via_iso_inv v (additiveIso b C).symm
        (cl a (refined_closed h q ρ z))).symm) |>.trans (AddEquiv.apply_symm_apply _ _)

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry
