module

public import ANNS.ChapterIII.MarkedEmbeddingStalk

/-! # ANNS III.2.71–72. Curvilinear analytic subspaces, including nonreduced ones. -/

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

def PrincipalMaximal (R : LocRingSpC) (x : R.space) : Prop :=
  (maximalIdeal (LocalRing R x)).IsPrincipal

theorem embedding_one_iff (R : LocRingSpC) (x : R.space) :
    EmbeddingAtMost R x 1 ↔ (maximalIdeal (LocalRing R x)).IsPrincipal := by
  constructor
  · rintro ⟨t,h⟩
    have e : range t = {t 0} := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact congrArg t (Subsingleton.elim i 0)
      rintro rfl
      exact ⟨0,rfl⟩
    rw [e] at h
    exact ⟨t 0,h⟩
  rintro ⟨z,hz⟩
  refine ⟨fun _ => z,?_⟩
  rw [Set.range_const]
  exact hz

/-- Curvilinearity is tested on the quotient analytic space. -/
def CurvilinearOver (I : DefiningIdeal R) (K : Set R.space) : Prop :=
  ∀ p : I.base, p.val ∈ K → PrincipalMaximal I.object p

theorem CurvilinearOver.test (g : IsComplexManifold R)
    (w : CurvilinearOver I K) (hd : ∀ x ∈ K ∩ I.support, 2 ≤ localDim R x)
    (hx : x ∈ K ∩ I.support) : LinearTest I x :=
  EmbeddingAtMost.linear_test g (p := (⟨x,hx.2⟩ : I.base))
    ((embedding_one_iff _ _).mpr (w ⟨x,hx.2⟩ hx.1)) (hd x hx)

theorem curvilinear_2_71 (g : IsComplexManifold R) (hi : I.IsCoherent)
    (hc : IsCompact K) (w : CurvilinearOver I K)
    (hd : ∀ x ∈ K ∩ I.support, 2 ≤ localDim R x) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) :=
  rank_2_71 g hi hc (fun _ hx => w.test g hd hx)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
