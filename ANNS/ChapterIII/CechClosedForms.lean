module

public import ANNS.ChapterIII.CechClosedConditions
public import ANNS.ChapterIII.CechHolomorphicEdge

/-! # ANNS III.2.161, (218). Pointwise tests for a closed descent relation -/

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

def Weak (f : Y →ₗ[ℂ] E.data.Form W p q) : Prop :=
  ∀ a : E.data.Display, ∀ x ∈ a.base, x ∈ W → ∀ i, ∀ d : Alg a.dim →ₗ[ℂ] ℂ,
    Continuous (fun y => d (Form.point (f y) a x i))

theorem weak_eq {f g : Y →ₗ[ℂ] E.data.Form W p q}
    (hf : Weak q f) (hg : Weak q g) :
    Condition (fun y => f y = g y) := by
  apply Condition.eq f g
  have he : {y | f y = g y} =
      {y | ∀ a : E.data.Display, ∀ x ∈ a.base, x ∈ W → ∀ i,
        Form.point (f y) a x i = Form.point (g y) a x i} := by
    ext y
    exact ⟨fun h _ _ _ _ _ => by rw [h],fun h => Form.point_ext h⟩
  rw [he]
  simp_rw [ofPred_forall]
  refine isClosed_iInter fun a => isClosed_iInter fun x => isClosed_iInter fun ha =>
    isClosed_iInter fun hw => isClosed_iInter fun i => ?_
  exact Cover.closed_eq _ _ (hf a x ha hw i) (hg a x ha hw i)

def restrictGlobal (W : Opens X) :
    D.Global p q →ₗ[ℂ] E.data.Form W p q :=
  (E.data.restrictForm p q le_top).comp (D.readForm p q).toLinearMap

theorem weak_global (W : Opens X) (f : Y →L[ℂ] D.Global p q) :
    Weak q ((restrictGlobal (p:=p) D q W).comp f.toLinearMap) := by
  intro a x ha hw i d
  apply ((D.point_continuous p q a ha i d).comp f.continuous).congr
  exact fun y => congrArg d (Form.point_restrict _ _ le_top ha hw i).symm

theorem weak_edge (W : Opens X) (f : Y →L[ℂ] HolSec h F W) :
    Weak 0 ((edge h C W).comp f.toLinearMap) :=
  fun a _ ha hw i d => (edge_continuous C h a hw ha i d).comp f.continuous

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry
