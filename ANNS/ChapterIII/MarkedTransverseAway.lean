module

public import ANNS.ChapterIII.MarkedTransverseStage

/-! # ANNS III.2.71–72. Adding any closed set disjoint from the order locus to the boundary controls. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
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

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}

theorem Labelled.away (u : Labelled R Z) (w : Respects R Z Z₀)
    (c : IsClosed W₀) (h : Disjoint Z₀ W₀) : Respects R (W₀ ∪ Z) Z₀ := by
  intro ι _ D b v
  let U : Opens R.space := ⟨W₀ᶜ,c.isOpen_compl⟩
  let i := inclusion R U
  apply CompatibleCenter.of_local
  intro x hx
  refine ⟨_,i,OpenLift.incl_open _ _,⟨⟨x,disjoint_left.mp h hx⟩,rfl⟩,
    u.pull_center w i (b.restrict i) ?_⟩
  rw [selected_inverse]
  intro y hy
  exact Or.resolve_left (v hy) y.property

theorem AdaptedResolution.away (v : AdaptedResolution Z A n K)
    (u : Labelled R Z) (c : IsClosed W₀) (h : Disjoint (locus A.ideal n) W₀) :
    AdaptedResolution (W₀ ∪ Z) A n K := by
  induction v with
  | finish e => exact .finish e
  | @shrink R T Z K A n i hi e _ ih =>
    apply AdaptedResolution.shrink i e
    rw [preimage_union]
    apply ih (u.pull i) (c.preimage i.val.base.hom.continuous)
    rw [A.locus_pull]
    exact disjoint_left.mpr fun _ ha hw => disjoint_left.mp h ha hw
  | @blow R T Z K F A n π b a w _ ih =>
    have g := u.simple.1.1.1
    have p := (centre_iff g A.finite b.smooth).mp a
    apply AdaptedResolution.blow b a (u.away w c (h.mono_left p))
    rw [union_assoc,preimage_union]
    apply ih (u.next b w) (c.preimage π.val.base.hom.continuous)
    exact disjoint_left.mpr fun _ ha hw =>
      disjoint_left.mp h (a.locus_up g A.finite b ha) hw

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
