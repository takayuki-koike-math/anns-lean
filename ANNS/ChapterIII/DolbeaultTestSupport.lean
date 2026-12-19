module

public import ANNS.ChapterIII.DolbeaultCompactSupports
public import ANNS.ChapterIII.CompactChernComplex

/-! # ANNS III.2.115. Identification of sheaf support and the support in the analytic estimates -/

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
variable {P}

theorem point_values (v : P.Form ⊤ p q) (a : P.Inside ⊤) (z : a.val.domain) (i : Fin r) :
    Form.point v a.val (a.val.e.symm z) i =
      values (P.asMixed ⊤ p q v) a z i := by
  rw [Form.point_eq _ _ a.property (a.val.from_domain z.property),Display.atPoint,
    a.val.e.right_inv z.property.1]
  rfl

theorem restrict_iff (v : P.Form ⊤ p q) (U : Opens X) :
    P.restrictForm p q (show U ≤ ⊤ from le_top) v = 0 ↔
      Supported (P.asMixed ⊤ p q v) (U : Set X)ᶜ := by
  constructor
  · intro he a z hz
    have hu : a.val.e.symm z ∈ U := not_not.mp hz
    funext i
    rw [← point_values,← Form.point_restrict v a.val (T := U) le_top
      (a.val.from_domain z.property) hu,he]
    exact Form.point_zero _ _ _
  · intro he
    apply Form.point_ext
    intro a x hx hu i
    have hz : a.e.symm (a.e x) = x := a.e.left_inv (a.source hx)
    let z : a.domain := ⟨_,a.to_domain hx⟩
    have ht : a.e.symm z ∉ (U : Set X)ᶜ := fun h ↦ h (hz.symm ▸ hu)
    have hh := point_values v ⟨a,le_top⟩ z i
    rw [he _ _ ht] at hh
    rw [Form.point_restrict v a le_top hx hu,Form.point_zero]
    exact hz ▸ hh

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n)

theorem tests_iff (v : P.Form ⊤ p q) :
    v ∈ compactA P b p q ↔ Hodge.Compact (P.asMixed ⊤ p q v) := by
  rw [compactA_iff]
  simp only [restrict_iff,Opens.coe_mk,compl_compl]
  exact ⟨fun ⟨L,h⟩ ↦ ⟨L,L.isCompact,h⟩,fun ⟨L,hl,h⟩ ↦ ⟨⟨L,hl⟩,h⟩⟩

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
