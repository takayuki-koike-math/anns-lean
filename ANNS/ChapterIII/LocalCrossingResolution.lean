module

public import ANNS.ChapterIII.LocalCrossingInduction

/-! # ANNS III.2.71–72. III.2.72 for normal crossings with bounded multiplicity or compact singular locus -/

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

theorem NC.compact (g : NC R) (h : IsComplexSpace R) (hr : Reduced R)
    (hc : IsCompact (singular R)) : FiniteResolution R := by
  obtain ⟨n,hn⟩ := Charts.bounded g h hc
  exact (g.bound h hr hn).finite

/-- Only local presentations are assumed. Neither the ambient manifold
nor the labels of the branches are required to agree on intersections. -/
theorem remark_2_72 (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x, LocalPresentation R x)
    (hc : IsCompact (singular R)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ Over π (singular R) ∧
      IsoOver π (smoothOpen R) ∧ Simple T (π.val.base ⁻¹' singular R) ∧
      (∃ n, Steps π (singular R) n) ∧
      ∃ t : Tower π (singular R), Prefix.Stationary t ∧ ∀ U : Opens R.space,
        {k : ℕ | ¬ IsoOver (t.edge k) (preOpen (t.initial k) U)}.Finite :=
  ((nc_iff h hr).mpr g).compact h hr hc

theorem bounded_2_72 (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x, LocalPresentation R x) (b : ∀ x, Depth.count R x ≤ n+1) :
    Desingularizes R n :=
  ((nc_iff h hr).mpr g).bound h hr b

theorem union_bound [Fintype ι] (h : Boundary D) (A : Finset ι) :
    Desingularizes (unionSpace D A) (A.card-1) :=
  (nc_union h A).bound (complex h A) (red h A)
    (fun p => (Depth.count_le h p).trans (by omega))

theorem embedded_bound (k : IsComplexSpace T) (hr : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (h : Boundary D)
    (he : range c.val.base = selected D A) :
    Desingularizes T (A.card-1) := by
  obtain ⟨e,_⟩ := equiv_union k hr hc h he
  have v := union_bound (h.relabel (chosen A)) Finset.univ
  rw [chosen_eq,Finset.card_univ,Fintype.card_coe] at v
  exact v.transport e.symm k hr

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
