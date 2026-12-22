module

public import ANNS.ChapterIII.PrincipalDiscreteAway

/-! # ANNS III.2.71–72. Disjoint unions of simple normal crossings divisors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
open Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.VanishingOrder IsLocalRing ComplexTangent
open PointBlowup
open QuotientCoherence (germAt)
open scoped ENat nonZeroDivisors
variable {n m k : ℕ} {I : DefiningIdeal R} {x : R.space}
open IdentityGluing
open Crossings LocalCoordinates
variable {W Z : Set R.space} {π : T ⟶ R} {ρ : S ⟶ T}

open Branches

theorem normal_congr (a : NormalAt R W x) (b : W =ᶠ[𝓝 x] Z) :
    NormalAt R Z x := by
  obtain ⟨c,s,hs,ha⟩ := a
  have ht : Tendsto c.i.val.base (𝓝 c.center) (𝓝 x) := by
    conv_rhs => rw [← c.atCenter]
    exact (embedding c.i).continuous.continuousAt
  refine ⟨c,s,hs,?_⟩
  filter_upwards [ht.eventually b,ha] with y e hy
  exact e.symm.trans hy

theorem normal_disjoint (a : Simple R W) (b : Simple R Z) (hs : Disjoint W Z)
    (hx : x ∈ W) : Codimension.atPoint R (W ∪ Z) x = 1 ∧ NormalAt R (W ∪ Z) x := by
  have hn : x ∈ Zᶜ := Set.disjoint_left.mp hs hx
  have he : W =ᶠ[𝓝 x] W ∪ Z := by
    filter_upwards [(analytic_closed b.1.1.2.1).isOpen_compl.eventually_mem hn] with y hy
    exact (or_iff_left hy).symm
  refine ⟨?_,normal_congr (a.1.2 _ hx) he⟩
  have hg : setGerm R x W = setGerm R x (W ∪ Z) := by
    apply setGerm_eq.mpr
    filter_upwards [he] with y e
    exact e
  unfold Codimension.atPoint Codimension.inside
  rw [← hg]
  exact a.1.1.2.2 x hx

theorem simple_disjoint (a : Simple R W) (b : Simple R Z) (hs : Disjoint W Z) :
    Simple R (W ∪ Z) := by
  have h (x : R.space) (hx : x ∈ W ∪ Z) :
      Codimension.atPoint R (W ∪ Z) x = 1 ∧ NormalAt R (W ∪ Z) x := by
    rcases hx with hx|hx
    · exact normal_disjoint a b hs hx
    rw [union_comm]
    exact normal_disjoint b a hs.symm hx
  refine ⟨⟨⟨a.1.1.1,analytic_union a.1.1.2.1 b.1.1.2.1,fun x hx => (h x hx).1⟩,
    fun x hx => (h x hx).2⟩,?_⟩
  intro A ha
  rcases ha.1.2.1.2 _ _ a.1.1.2.1 b.1.1.2.1 ha.1.2.2 with hw|hz
  · exact a.2 _ ⟨⟨ha.1.1,ha.1.2.1,hw⟩,fun B hb he =>
      ha.2 ⟨hb.1,hb.2.1,hb.2.2.trans subset_union_left⟩ he⟩
  exact b.2 _ ⟨⟨ha.1.1,ha.1.2.1,hz⟩,fun B hb he =>
    ha.2 ⟨hb.1,hb.2.1,hb.2.2.trans subset_union_right⟩ he⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
