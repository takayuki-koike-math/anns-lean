module

public import ANNS.ChapterIII.LocalCrossingSides

/-! # ANNS III.2.71–72. Local charts lift and the upper bound falls by one globally -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

open Separation
variable {P Q : SetGerm R x} {c : T ⟶ R} {b : S ⟶ R}

open Depth
variable {k d : ℕ} {E : σ → Set R.space}

attribute [local instance] Piece.immersion Piece.fin
variable (a : Piece E)

theorem Piece.up (d : Stage π (atLeast R n)) (hn : 2 ≤ n) (he : a.parts.card = n)
    (hy : π.val.base y ∈ a.region) :
    (∃ b : Piece (newMarks π (atLeast R n) E), y ∈ b.region) ∧ Depth.count T y < n := by
  subst n
  have hc : a.parts.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨L,u,f,k,_⟩ := a.good.next hc
  obtain ⟨q,eq,s⟩ := restrict_step a.good (Finset.Subset.refl _) hn f
  obtain ⟨t⟩ := Depth.compare a.enter a.good d s
  have e : a.enter.val.base ⁻¹' atLeast R a.parts.card =
      Separation.center a.walls a.parts a.parts :=
    (a.locus d.over.target _).trans (deepest a.good _)
  let b : Piece (newMarks π (atLeast R a.parts.card) E) :=
    ⟨L,Option a.idx,inferInstance,upstairs u a.walls a.parts,k,carried a.parts,
      extendSide a.side,a.apart_up,t.lift,t.immersion,a.sides hc f eq t e⟩
  obtain ⟨z,hz⟩ := t.above hy
  refine ⟨⟨b,z,hz⟩,?_⟩
  rw [← hz,count_open t.lift d.over.source (complex k (carried a.parts))]
  exact drops a.good hc f z

theorem Charts.up (g : Charts E) (b : Bounded R n) (hn : 2 ≤ n)
    (d : Stage π (atLeast R n)) :
    Charts (newMarks π (atLeast R n) E) ∧ Bounded T (n-1) := by
  have ht (y : T.space) :
      (∃ a : Piece (newMarks π (atLeast R n) E), y ∈ a.region) ∧ Depth.count T y < n := by
    obtain ⟨a,ha,he⟩ := g.size d.over.target b (π.val.base y)
    exact a.up d hn he ha
  refine ⟨fun y => (ht y).1,fun y => ?_⟩
  have := (ht y).2
  omega

theorem NC.drop (g : NC R) (b : Bounded R n) (hn : 2 ≤ n)
    (d : Stage π (atLeast R n)) : NC T ∧ Bounded T (n-1) := by
  obtain ⟨k,t⟩ := Charts.up g b hn d
  exact ⟨k.forget d.over.source d.over.sourceReduced,t⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
