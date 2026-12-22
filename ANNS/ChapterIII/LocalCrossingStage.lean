module

public import ANNS.ChapterIII.LocalCrossingAnalytic

/-! # ANNS III.2.71–72. The highest nontrivial branch locus is a globally defined smooth closed center -/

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

theorem Charts.smooth (g : Charts E) (h : IsComplexSpace R)
    (b : Bounded R n) (hn : 2 ≤ n) : Smooth R (atLeast R n) := by
  refine ⟨g.analytic h n,fun x hx => ?_⟩
  obtain ⟨a,⟨p,rfl⟩,he⟩ := g.center h x
  have hz := top_smooth a.good hn (he.trans_le (b _))
  rw [← a.locus h n] at hz
  obtain ⟨m,hm⟩ := hz.2 p hx
  exact ⟨m,(SmoothLocus.open_iff a.enter _).mpr hm⟩

theorem Charts.subset (g : Charts E) (h : IsComplexSpace R) (hn : 2 ≤ n) :
    atLeast R n ⊆ singular R := (Depth.anti R hn).trans (g.two h).le

theorem Charts.stage (g : Charts E) (h : IsComplexSpace R) (hr : Reduced R)
    (b : Bounded R n) (hn : 2 ≤ n) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Stage π (atLeast R n) ∧
      Over π (atLeast R n) ∧ BlowsUp (vanishing R (atLeast R n)) π :=
  Gluing.stage h hr (g.smooth h b hn)
    ((dense_outside h hr).mono (compl_subset_compl.mpr (g.subset h hn)))

theorem Charts.manifold (g : Charts E) (h : IsComplexSpace R)
    (b : Bounded R 1) : IsComplexManifold R := by
  apply (manifold_iff_nonSingular h).mpr
  intro x
  by_contra he
  exact ((g.two h).symm.trans (b.empty (by decide))).le (show x ∈ singular R from he)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
