module

public import ANNS.ChapterIII.MarkedPointTailLocal

/-! # ANNS III.2.71–72. Passing discreteness to the full sequence on one neighborhood -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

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
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k} {H : FiniteIdeal L}

theorem point_tail_of_locus (g : IsComplexManifold R)
    (h : locus A.ideal n ⊆ reductionRegion A n) : PointTail A n := by
  constructor
  intro T π k r D f v
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro y hy
  obtain ⟨S,i,hi,p,w⟩ := h (f.follow.loci g hy)
  obtain ⟨L,q,Y,s,d⟩ := f.localize i
  obtain ⟨z,rfl⟩ := Y.above p
  have e := w.result.2.discrete d v
  rw [D.locus_pull] at e
  obtain ⟨U,hu,a⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp e z hy
  refine ⟨Y.lift.val.base '' U,(embedding Y.lift).isOpenMap _ hu,Subset.antisymm ?_
    (singleton_subset_iff.mpr ⟨⟨z,(a.ge (mem_singleton z)).1,rfl⟩,hy⟩)⟩
  rintro _ ⟨⟨x,hx,rfl⟩,u⟩
  exact congrArg Y.lift.val.base (show x = z from a.le ⟨hx,u⟩)

theorem reduction_near (g : IsComplexManifold R)
    (h : K ∩ locus A.ideal n ⊆ reductionRegion A n) :
    ∃ U : Opens R.space, K ⊆ U ∧
      RegularMark (A.pull (inclusion R U)) n ∧ PointTail (A.pull (inclusion R U)) n := by
  let U : Opens R.space := ⟨reductionRegion A n ∪ (locus A.ideal n)ᶜ,
    (reduction_open A n).union (analytic_closed (analytic_locus g A.finite n)).isOpen_compl⟩
  let i := inclusion R U
  have p : locus (A.pull i).ideal n ⊆ reductionRegion (A.pull i) n := by
    rw [FiniteIdeal.locus_pull,reduction_pull]
    exact fun y hy => Or.resolve_right y.property fun e => e hy
  have w := OpenRestriction.manifold i g
  exact ⟨U,fun x hx => or_iff_not_imp_right.mpr (fun e => h ⟨hx,not_not.mp e⟩),
    regular_of_locus w (p.trans (reduction_regular _ _)),point_tail_of_locus w p⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
