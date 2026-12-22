module

public import ANNS.ChapterIII.CurveChangeIso

/-! # ANNS III.2.142. The degree of an arbitrary line is independent of the resolution of a prime curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open Cartier.Pullback Cartier.Puncture
namespace Branch

theorem degree_over (B C : Branch R) (e : B.atlas.object ≅ C.atlas.object)
    (he : e.hom ≫ C.map = B.map) : B.degree = C.degree := by
  let D : Branch C.atlas.object := { B with map := e.hom }
  have h₁ : LeftInverse e.inv.val.base D.toFun := fun y =>
    congrArg (fun f : B.atlas.object ⟶ B.atlas.object => f.val.base y) e.hom_inv_id
  have h₂ : RightInverse e.inv.val.base D.toFun := fun y =>
    congrArg (fun f : C.atlas.object ⟶ C.atlas.object => f.val.base y) e.inv_hom_id
  have hf : Bijective D.toFun := ⟨h₁.injective,h₂.surjective⟩
  have hg : ∀ y,Surjective (sharp D.map y) := section_surj e.hom_inv_id
  apply AddMonoidHom.ext
  intro L
  rw [B.degree_eq,C.degree_eq,← he,restrict_comp]
  exact bijective_degree C.pure D hf hg _

variable (h : IsComplexManifold R) (b : PureDim R 2) (P : Weil.Component R)
    (hc : IsCompact P.val)

def resolved (h : IsComplexManifold R) (b : PureDim R 2) (P : Weil.Component R)
    (hc : IsCompact P.val) (s : Source R P.val) : Branch R :=
  fromSource s (example_2_31_i h) P.property.1 P.property.2.1 hc (dim_prime h b P)

theorem resolved_degree (s u : Source R P.val) :
    (resolved h b P hc s).degree = (resolved h b P hc u).degree := by
  let _ := compact_up s P.property.1 hc
  let _ := compact_up u P.property.1 hc
  let _ : Nonempty (Reduction.regularPart R P.val) :=
    (regular_connected (example_2_31_i h) P.property.1 P.property.2.1).nonempty.to_subtype
  obtain ⟨e,he⟩ := CurveChange.compare s u (s.pure (dim_prime h b P)) (u.pure (dim_prime h b P)) h
  exact degree_over _ _ e he
end Branch

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection