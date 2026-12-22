module

public import ANNS.ChapterIII.MarkedLiftChangeChart

/-! # ANNS III.2.71–72. Following each old and new boundary label through a sequence of open charts and blowups. -/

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

variable {t : Route q k}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
variable {f f' : S ⟶ T} {z : S.space} {H₂ C₁ : FiniteIdeal T}
    {B₁ : FiniteIdeal R} {V₂ : Set S.space}
attribute [local instance] EquationChange.lOpen EquationChange.rOpen

namespace Route

def index : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} →
    Route π k → Type → Type
  | _,_,_,_,@Route.chart _ _ _ _,ι => ι
  | _,_,_,_,@Route.blow _ _ _ _ _,ι => Option ι
  | _,_,_,_,@Route.comp _ _ _ _ _ _ _ r s,ι => index s (index r ι)

def family : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} →
    (r : Route π k) → {ι : Type} → (ι → Set R.space) → r.index ι → Set T.space
  | _,_,_,_,@Route.chart _ _ i _,_,ℱ => inverse i ℱ
  | _,_,π,_,@Route.blow _ _ _ Z _,_,ℱ => after π ℱ Z
  | _,_,_,_,@Route.comp _ _ _ _ _ _ _ r s,_,ℱ => family s (family r ℱ)

theorem index_finite (r : Route π k) (ι : Type) [Finite ι] : Finite (r.index ι) := by
  induction r generalizing ι with
  | chart i => exact inferInstanceAs (Finite ι)
  | blow b => exact inferInstanceAs (Finite (Option ι))
  | comp r s ih il =>
    let _ := ih ι
    exact il (r.index ι)

theorem family_chart (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (ℱ : ι → Set R.space) :
    (chart i).family ℱ = inverse i ℱ := rfl

theorem family_blow (b : Stage π Z) (ℱ : ι → Set R.space) :
    (blow b).family ℱ = after π ℱ Z := rfl

theorem family_comp (r : Route π k) (s : Route ρ d) (ℱ : ι → Set R.space) :
    (r.comp s).family ℱ = s.family (r.family ℱ) := rfl

end Route

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
