module

public import ANNS.ChapterIII.LineClosed
public import ANNS.ChapterIII.RealDeRham

/-! # ANNS III.2.21. Mini-Exercise III.2.21 in the quotient by exact real forms -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

namespace Metric

open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} (h h' : L.Metric) (a b c : L.Display)

def chernCocycle (U : Opens X) : L.ClosedReal U 2 :=
  ⟨h.chernReal U,LinearMap.mem_ker.mpr (Subtype.ext (funext fun a ↦ by
    change d (direction a.val.domain) (chernScale • h.lineTheta a.val) = 0
    rw [map_smul,h.lineTheta_closed,smul_zero]))⟩

def realClass (U : Opens X) : L.DR U 2 := L.drClass U 2 (h.chernCocycle U)

theorem exact_difference (U : Opens X) :
    L.realD U 1 (h.realPrimitive h' U) = h'.chernReal U - h.chernReal U :=
  Subtype.ext (funext (h.realPrimitive_formula h'))

theorem mini_2_21 (U : Opens X) : h'.realClass U = h.realClass U :=
  (L.dr_equal_iff (k := 1) (h'.chernCocycle U) (h.chernCocycle U)).mpr
    ⟨h.realPrimitive h' U,Subtype.ext (h.exact_difference h' U)⟩

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
