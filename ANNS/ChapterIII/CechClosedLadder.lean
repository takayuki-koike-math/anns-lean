module

public import ANNS.ChapterIII.CechWitnessFaces

/-! # ANNS III.2.161, (218). The simultaneous descent relation is a closed linear subspace -/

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

abbrev Family (F : Object A s) (V : κ → Opens X) (q : ℕ) :=
  ∀ t : Fin (q+1) → κ, HolSec h F (cut V t)

def Ladder (C : E.data.Encoding F.data p) (D : Cover E.data) (V : κ → Opens X)
    (a : Family h F V (q+1)) (B : Witness D p κ) (f : D.Global p (q+1)) : Prop :=
  (∀ t : Fin (q+2) → κ,
    restrictGlobal D 0 (cut V t) (alt D 0 q t B) = edge h C (cut V t) (a t)) ∧
  (∀ i j : ℕ, i+j+1=q → ∀ t : Fin (j+2) → κ,
    restrictGlobal D (i+1) (cut V t) (alt D (i+1) j t B) =
      restrictGlobal D (i+1) (cut V t) (vertical D i (j+1) t B)) ∧
  (∀ t : Fin 1 → κ, restrictGlobal D (q+1) (cut V t) (vertical D q 0 t B) =
    restrictGlobal D (q+1) (cut V t) f)

theorem ladder_condition (V : κ → Opens X)
    (a : ∀ t : Fin (q+2) → κ, Y →L[ℂ] HolSec h F (cut V t))
    (L : Y →L[ℂ] Witness D p κ) (f : Y →L[ℂ] D.Global p (q+1)) :
    Condition (fun y => Ladder h q C D V (fun t => a t y) (L y) (f y)) := by
  refine Condition.and (Condition.all fun t => ?_) (Condition.and
    (Condition.all fun i => Condition.all fun j => Condition.all fun _ =>
      Condition.all fun t => ?_) (Condition.all fun t => ?_))
  · exact weak_eq 0 (weak_global D 0 _ ((alt D 0 q t).comp L)) (weak_edge C h _ (a t))
  · exact weak_eq (i+1) (weak_global D (i+1) _ ((alt D (i+1) j t).comp L))
      (weak_global D (i+1) _ ((vertical D i (j+1) t).comp L))
  · exact weak_eq (q+1) (weak_global D (q+1) _ ((vertical D q 0 t).comp L))
      (weak_global D (q+1) _ f)

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry
