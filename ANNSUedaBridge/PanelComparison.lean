module

public import ANNSUedaBridge.PanelGerms

/-! # ANNS IV.2.27. The actual germ and jet cohomology classes of analytic cocycles. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions
namespace Panels
variable (D : Panels C)

def analytic (a : D.cycles) : Cycle (convergent C) D.trace where
  total := D.total
  val i j p hi hj := stalk (a.val i j) p.val ⟨hi,hj⟩
  regular i j := by
    let W := D.patch i ⊓ D.patch j
    intro p
    exact ⟨W,W.isOpen,p.property,lift (a.val i j).val,regular _,fun _ _ => rfl⟩
  add i j k p hi hj hk :=
    stalk_relation (fun x hx hy _ => a.property i j k x hx.1 hx.2 hy.2)

def toGerm : D.cycles →ₗ[ℂ] (convergent C).HOne where
  toFun a := (D.analytic a).cohomology
  map_add' a b := Cycle.class_sum _ _ _
    ⟨id,fun _ => le_rfl⟩ ⟨id,fun _ => le_rfl⟩
    (fun i j p hi hj => stalk_add (a.val i j) (b.val i j) (x := p.val) ⟨hi,hj⟩)
  map_smul' z a :=
    ((D.analytic a).natural (D.analytic (z • a))
      (fun p => AddMonoidHom.mulLeft ((holAction C).value p z)) ((holAction C).regular z)
      (fun i j p hi hj => (stalk_smul z (a.val i j) (x := p.val) ⟨hi,hj⟩).symm)).symm

def toJet (n : ℕ) : D.cycles →ₗ[ℂ] (jets C n).HOne :=
  (linearRestriction C n).comp D.toGerm

def finiteCycle (a : D.cycles) (n : ℕ) : Cycle (jets C n) D.trace :=
  (D.analytic a).transform (jets C n) (projection n) (projects n)

theorem finite_class (a : D.cycles) (n : ℕ) :
    (D.finiteCycle a n).cohomology = D.toJet n a :=
  (D.analytic a).transformed (jets C n) (projection n) (projects n)

end Panels

end
end ANNS.ChapterIV.JetTopology
