module

public import ANNS.ChapterIII.DolbeaultTestSupport

/-! # ANNS III.2.115. The complex used for the L² estimates is the compact Dolbeault complex -/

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

open Hodge

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n) (p : ℕ)

variable (q : ℕ)

def asTest : compactA P b p q ≃ₗ[ℂ] Tests P p q where
  toFun v := ⟨P.asMixed ⊤ p q v.val,v.val.property.2,(tests_iff b _).mp v.property⟩
  invFun t := by
    let v : P.Form ⊤ p q := ⟨t.val.val,t.val.property,test_degree t⟩
    exact ⟨v,(tests_iff b v).mpr (test_compact t)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem asTest_d (v : compactA P b p q) :
    asTest P b p (q+1) (dc P b p q v) = testD P p q (asTest P b p q v) := rfl

theorem asTest_inv_d (t : Tests P p q) :
    (asTest P b p (q+1)).symm (testD P p q t) =
      dc P b p q ((asTest P b p q).symm t) := rfl

omit [T2Space X] [SigmaCompactSpace X] in
theorem asMixed_d (v : P.Form ⊤ p q) :
    P.asMixed ⊤ p (q+1) (P.dbar ⊤ p q v) =
      Hodge.anti P ⊤ (P.asMixed ⊤ p q v) := rfl

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
