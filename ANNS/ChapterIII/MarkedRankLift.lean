module

public import ANNS.ChapterIII.MarkedRankRegion

/-! # ANNS III.2.71–72. From a local regular mark on the trace to a regular mark on the ambient chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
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

variable {O O' : Type} [CommRing O] [CommRing O'] {I₀ J₀ P₀ : Ideal O} {I₁ : Ideal O'}

theorem CoefficientTransform.regular (c : CoefficientTransform A n M C)
    (a : RegularMark (C.pull M.ideal.inclusionMap) (factorial (n+1))) :
    RegularMark A (n+1) :=
  ⟨c.contact.maximal_succ,c.full_termination (a.order.dense c.space (C.pull _).finite)
    a.termination⟩

theorem CoefficientTransform.regular_at (c : CoefficientTransform A n M C) (p : M.ideal.base)
    (h : p ∈ regularRegion (C.pull M.ideal.inclusionMap) (factorial (n+1))) :
    p.val ∈ regularRegion A (n+1) := by
  obtain ⟨T,j,hj,hp,a⟩ := h
  obtain ⟨U,v,e⟩ := M.extend_window (K := {p.val}) (OpenLift.image j) (by
    intro b hb
    have r : b = p := Subtype.ext hb
    exact r.symm ▸ hp)
  let i := inclusion R U
  refine ⟨_,i,OpenLift.incl_open _ _,⟨⟨p.val,v (mem_singleton _)⟩,rfl⟩,(c.restrict i).regular ?_⟩
  obtain ⟨l,hl,t,w⟩ := M.slice C i
  rw [w]
  apply a.smaller j l c.space (factorial_pos _)
  rintro _ ⟨b,rfl⟩
  apply e
  change (l ≫ M.ideal.inclusionMap).val.base b ∈ (U : Set R.space)
  rw [t]
  exact ((M.pull i).ideal.inclusionMap.val.base b).property

theorem regular_of_locus (g : IsComplexManifold R)
    (h : locus A.ideal n ⊆ regularRegion A n) : RegularMark A n := by
  constructor
  · intro x hx
    obtain ⟨S,i,hi,⟨y,rfl⟩,a⟩ := h (locus_anti A.ideal (Nat.le_succ _) hx)
    have p := a.order y
    rw [FiniteIdeal.locus_pull] at p
    exact p hx
  apply FullTermination.of_local g
  intro x hx
  obtain ⟨S,i,hi,e,a⟩ := h hx
  exact ⟨S,i,hi,e,a.termination⟩

theorem regular_near (g : IsComplexManifold R) (hn : 0 < n)
    (h : K ∩ locus A.ideal n ⊆ regularRegion A n) :
    ∃ U : Opens R.space, K ⊆ U ∧ RegularMark (A.pull (inclusion R U)) n := by
  let U : Opens R.space := ⟨regularRegion A n ∪ (locus A.ideal n)ᶜ,
    (regularRegion_open A n).union (analytic_closed (analytic_locus g A.finite n)).isOpen_compl⟩
  let i := inclusion R U
  refine ⟨U,fun x hx => or_iff_not_imp_right.mpr (fun e => h ⟨hx,not_not.mp e⟩),
    regular_of_locus (OpenRestriction.manifold i g) ?_⟩
  rw [FiniteIdeal.locus_pull,regularRegion_pull _ g hn]
  exact fun y hy => Or.resolve_right y.property fun e => e hy

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
