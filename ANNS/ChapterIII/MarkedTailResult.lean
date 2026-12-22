module

public import ANNS.ChapterIII.MarkedTailLog

/-! # ANNS III.2.71–72. Log resolution and (168) from independent linear parts in any ambient dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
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

/-- The condition only tests the first-order classes in the given ideal. -/
def LinearTest (I : DefiningIdeal R) (x : R.space) : Prop :=
  ∃ d : ℕ, localDim R x ≤ ↑(d+2) ∧ LinearRankAtLeast (I.atPoint x) (d+1)

theorem linear_test_iff (g : IsComplexManifold R) :
    LinearTest A.ideal x ↔ RankTest g A 0 x := by
  rw [RankTest,FiniteIdeal.derived_zero]
  rfl

theorem linear_log (g : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hc : IsCompact K) (w : ∀ x ∈ K ∩ I.support, LinearTest I x) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U), LogResolution (Resolution.restrict I U) π := by
  let A : FiniteIdeal R := ⟨I,hi⟩
  have u : ∀ x ∈ K ∩ locus A.ideal (0+1), RankTest g A 0 x := by
    rw [zero_add,locus_one]
    exact fun x hx => (linear_test_iff g).mp (w x hx)
  exact (clean_rank g u hc).log

theorem rank_2_71 (g : IsComplexManifold R) (hi : I.IsCoherent)
    (hc : IsCompact K) (w : ∀ x ∈ K ∩ I.support, LinearTest I x) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) := by
  obtain ⟨U,hU,T,π,a⟩ := linear_log g hi.1 hc w
  exact ⟨U,hU,T,π,a,a.formula_168⟩

theorem two_germs_2_71 (g : IsComplexManifold R) (hi : I.IsCoherent) (hc : IsCompact K)
    (hd : ∀ x ∈ K ∩ I.support, localDim R x ≤ 3)
    (w : ∀ x ∈ K ∩ I.support,
      ∃ u ∈ I.atPoint x, u ∉ maximalIdeal (LocalRing R x) ^ 2 ∧
      ∃ v ∈ I.atPoint x, v ∉ maximalIdeal (LocalRing R x) ^ 2 ⊔ Ideal.span {u}) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) := by
  apply rank_2_71 g hi hc
  intro x hx
  obtain ⟨u,a,b,v,t,f⟩ := w x hx
  exact ⟨1,by simpa using hd x hx,u,a,b,v,t,f,True.intro⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
