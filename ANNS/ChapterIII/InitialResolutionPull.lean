module

public import ANNS.ChapterIII.ResolutionPrefixLocal

/-! # ANNS III.2.71–72. Principal stalks along a given set under open base change -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 860000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification IdentityGluing
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
variable {I : DefiningIdeal R}
open LocalEquation
open Reduction
variable {α : Type} {F : Finset α} {P : α → Set R.space} {r : α → ℕ}
    {snc inv : Prop}
open OpenRestriction Separated
variable {x : R.space} {K : Set R.space}
open PointBlowup PointPrincipal
open IsLocalRing

theorem AlongSet.pull [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : AlongSet I π W n) (D : Square i ρ π) (s : Steps ρ (i.val.base ⁻¹' W) m) :
    AlongSet (extendIdeal i I) ρ (i.val.base ⁻¹' W) m := by
  refine ⟨OpenRestriction.manifold D.lift a.smooth,s,OpenRestriction.modification D a.modification,
    simple_square D a.crossings,?_⟩
  intro y hy
  rw [← D.ideal]
  apply principal_pull D.lift
  apply a.principal
  rw [D.point]
  exact hy

theorem AlongSet.restrict_to (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : AlongSet I π W n) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T) (m : ℕ), m ≤ n ∧
      AlongSet (extendIdeal i I) ρ (i.val.base ⁻¹' W) m ∧ Nonempty (Square i ρ π) := by
  obtain ⟨S,ρ,m,hm,s,⟨D⟩⟩ := restrict_steps a.steps i
  exact ⟨S,ρ,m,hm,a.pull D s,⟨D⟩⟩

theorem AlongSet.solve_on (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : AlongSet I π W n) (hc : I.IsCoherent)
    (e : range i.val.base ∩ I.support = W) :
    ∃ m ≤ n, Solved (extendIdeal i I) m True True := by
  obtain ⟨S,ρ,m,hm,t,_⟩ := a.restrict_to i
  have eq : i.val.base ⁻¹' W = (extendIdeal i I).support := by
    rw [extend_support,← e]
    ext x
    exact and_iff_right (mem_range_self x)
  rw [eq] at t
  have k := t.toResolution (extend_coherent i t.modification.target hc)
  exact ⟨m,hm,S,ρ,t.steps,k.smooth,fun _ => k.principal.normal,
    fun _ => k.principal.invertible⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
