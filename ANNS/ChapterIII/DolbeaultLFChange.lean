module

public import ANNS.ChapterIII.DolbeaultLFOperator
public import ANNS.ChapterIII.DolbeaultStrictLF

/-! # ANNS III.2.115. Changing the cover and compact exhaustion simultaneously -/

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


open ANNS.SmoothFunctions
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

namespace FormTopology
open Positivity Set.powersetCard Topology

namespace Cover
variable (C : Cover P) (p q : ℕ)

open ANNS.LocallyConvexFinal ANNS
variable [T2Space X]

variable (K : CompactExhaustion X) (D : Cover P) (L : CompactExhaustion X)

def changeLFMap : C.LF p q K →L[ℂ] D.LF p q L :=
  C.compactMap p q K L (C.changeCover p q D).toContinuousLinearMap fun _ _ h ↦ h

def changeLF : C.LF p q K ≃L[ℂ] D.LF p q L where
  toLinearMap := (C.changeLFMap p q K D L).toLinearMap
  invFun := D.changeLFMap p q L C K
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (C.changeLFMap p q K D L).continuous
  continuous_invFun := (D.changeLFMap p q L C K).continuous

theorem changeLF_eq (v : C.LF p q K) :
    D.readForm p q (D.into p q L (C.changeLF p q K D L v)) =
      C.readForm p q (C.into p q K v) := rfl

theorem changeLF_d (v : C.LF p q K) :
    D.differentialC p q L (C.changeLF p q K D L v) =
      C.changeLF p (q+1) K D L (C.differentialC p q K v) := rfl

end Cover

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
