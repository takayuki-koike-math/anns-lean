import ANNS.ChapterIII.ComplexSpaces

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open scoped Manifold ContDiff Topology Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {n m : ℕ}

open TopologicalSpace CategoryTheory CategoryTheory.Limits
open ANNS.ChapterII.Ringed

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096


-- III.2.27–28
example {S : Set X} (h : A.AnalyticSubset S) :
    (A.vanishing S).support = S ∧ Reduced (A.vanishing S).object :=
  ⟨Atlas.vanishing_support h,Atlas.vanishing_reduced A S⟩

example {R : LocRingSpC} (J : DefiningIdeal R) (p : J.base) :
    (LocalRing R p.val ⧸ J.atPoint p.val) ≃+* LocalRing J.object p :=
  J.stalkQuotient p

example {R T : LocRingSpC} (J : DefiningIdeal R) (u : T ⟶ R) (h : J.Vanishes u) :
    ∃! g : T ⟶ J.object, g ≫ J.inclusionMap = u :=
  (J.universal u).mp h

-- III.2.29–30
example {R : LocRingSpC} (h : IsComplexSpace R) : LocallyCompactSpace R.space :=
  remark_2_30 h

-- III.2.31
open Atlas.DoublePoint

example : stalk 1 ≃+* DualNumber ℂ := double

example : infinitesimal ≠ 0 ∧ infinitesimal ^ 2 = 0 :=
  ⟨infinitesimal_ne,infinitesimal_square⟩

example : Reduced Node.J.object ∧ SingularAt Node.J.object Node.origin :=
  ⟨Node.reduced,Node.singular⟩

example (p : Node.J.base) (h : p ≠ Node.origin) : ModeledAt Node.J.object p 1 :=
  Node.away p h

-- III.2.32
example : ¬ Atlas.line.AnalyticSubset Vanishing.sequenceSet :=
  Atlas.PlaneAnalytic.sequence
