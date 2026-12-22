module

public import ANNS.ChapterIII.MarkedEmbeddingPrincipal

/-! # ANNS III.2.71–72. A curvilinear derivative scheme ensures reduction at arbitrary positive weight. -/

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

variable [IsLocalRing O] [IsNoetherianRing O]

theorem CurvilinearOver.rank (g : IsComplexManifold R)
    (w : CurvilinearOver (A.derived g n).ideal K)
    (hd : ∀ x ∈ K ∩ locus A.ideal (n+1), 2 ≤ localDim R x)
    (hx : x ∈ K ∩ locus A.ideal (n+1)) : RankTest g A n x := by
  have e : (A.derived g n).ideal.support = locus A.ideal (n+1) := by
    rw [← locus_one,A.derived_locus g (by decide : 0 < 1),add_comm]
  exact w.test g (by rw [e]; exact hd) (by rw [e]; exact hx)

theorem clean_curvilinear (g : IsComplexManifold R) (hc : IsCompact K)
    (w : CurvilinearOver (A.derived g n).ideal K)
    (hd : ∀ x ∈ K ∩ locus A.ideal (n+1), 2 ≤ localDim R x) :
    CleanNear g ∅ A (n+1) K :=
  clean_rank g (fun _ hx => w.rank g hd hx) hc

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
