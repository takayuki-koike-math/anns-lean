module

public import ANNS.ChapterIII.IntersectionBranch
public import ANNS.ChapterIII.PrimeDimension
public import ANNS.ChapterIII.OkaGlobalComponents

/-! # ANNS III.2.142. Compact analytic curves and their finite set of prime components -/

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

open Weil Components Dimension AnalyticGeometry.Codimension
variable (h : IsComplexManifold R) (b : PureDim R 2)

/-- The hypotheses on C in Definition III.2.142, phrased on its reduced subspace. -/
structure Curve (R : LocRingSpC) (Z : Set R.space) : Prop where
  analytic : AnalyticSubset R Z
  compact : IsCompact Z
  pure : ∀ z, localDim (subspace R Z) z = 1

theorem finite_components (c : Curve R Z) (hs : IsComplexSpace R) :
    Finite (components R Z) := by
  have h₁ := (Components.locally_finite hs c.analytic).finite_nonempty_inter_compact c.compact
  have hu : {P : components R Z | (P.val ∩ Z).Nonempty} = univ := by
    apply eq_univ_of_forall
    intro P
    obtain ⟨x,hx⟩ := P.property.1.2.1.1
    exact ⟨x,hx,P.property.1.2.2 hx⟩
  rw [hu] at h₁
  exact finite_univ_iff.mp h₁

include b in
theorem codimension_one (c : Curve R Z) : PureCodim R Z 1 := by
  intro x hx
  let y : (vanishing R Z).base := ⟨x,(support_vanishing c.analytic).ge hx⟩
  exact atPoint_eq (smooth (b x)) ((closed_germ Z y).symm.trans (c.pure y))

def primeOf (c : Curve R Z) (h : IsComplexManifold R) (b : PureDim R 2)
    (P : components R Z) : Weil.Component R :=
  ⟨P.val,component_prime (example_2_31_i h) (constant_manifold h)
    c.analytic (codimension_one b c) P.property⟩

theorem compact_component (c : Curve R Z) (P : components R Z) : IsCompact P.val :=
  c.compact.of_isClosed_subset (analytic_closed P.property.1.1) P.property.1.2.2

include h b in
theorem dim_prime (P : Weil.Component R) :
    ∀ z, localDim (subspace R P.val) z = 1 := by
  intro z
  let hs := example_2_31_i h
  obtain ⟨m,hm⟩ := P.property.2.1.pure hs P.property.1
  have e := Codimension.closed_add hs _ (theorem_2_163 hs P.property.1).1 z
    (smooth (b z.val)) (hm.2 z)
  have he := (congrArg (fun E => Codimension.atPoint R E z.val)
    (support_vanishing P.property.1)).trans
    (P.property.2.2 _ ((support_vanishing P.property.1).le z.property))
  rw [he] at e
  rw [show localDim (subspace R P.val) z = m from hm.2 z,show m = 1 by omega,Nat.cast_one]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection