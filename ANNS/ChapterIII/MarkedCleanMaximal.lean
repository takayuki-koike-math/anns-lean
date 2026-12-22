module

public import ANNS.ChapterIII.MarkedThresholdGeometric

/-! # ANNS III.2.71–72. Equivalent geometric maximal-order input without labels or prescribed multiplicities -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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
open Components

def CleanMaximal (δ : Dimension.Value) : Prop :=
  ∀ {R : LocRingSpC} (g : IsComplexManifold R)
    {Z : Set R.space} {A : FiniteIdeal R} {n : ℕ} {K : Set R.space},
    Simple R Z → (∀ x, localDim R x ≤ δ) → IsCompact K → 0 < n →
      MaximalOrder A.ideal n → CleanNear g Z A n K

theorem CleanMaximal.labelled (w : CleanMaximal δ) : Threshold.MaximalCase δ := by
  intro R ι _ D h A n K hd hc hn z
  exact (Threshold.geometric_iff h hc).mpr (w h.manifold (h.simple _) hd hc hn z)

theorem Threshold.MaximalCase.geometric (w : Threshold.MaximalCase δ)
    (b : Simple R Z) (hd : ∀ x, localDim R x ≤ δ) (hc : IsCompact K)
    (hn : 0 < n) (a : ∀ x ∈ K, A.atPoint x ≠ ⊥) :
    CleanNear b.1.1.1 Z A n K := by
  obtain ⟨U,ι,hι,D,f,hU,e,_⟩ := Divisorial.simultaneous b hc
  let j := inclusion R U
  have t : K ⊆ range j.val.base := by rw [OpenLift.incl_range]; exact hU
  have d : ∀ y, localDim (R.restrict U) y ≤ δ := by
    intro y
    rw [← Dimension.open_eq j]
    exact hd _
  apply CleanNear.descend j t
  rw [← e]
  apply Threshold.Near.clean (h := f)
  apply w.near f d (compact_preimage_open j t hc) hn
  intro y hy
  rw [FiniteIdeal.pull_at]
  intro z
  have u := a (j.val.base y) hy
  apply u
  rw [← (A.atPoint _).comap_map_of_bijective (Pullback.sharp j y) (openStalk j y).bijective,z]
  exact Ideal.comap_bot_of_injective (Pullback.sharp j y) (openStalk j y).injective

theorem clean_maximal_iff (δ : Dimension.Value) :
    CleanMaximal δ ↔ Threshold.MaximalCase δ := by
  refine ⟨CleanMaximal.labelled,?_⟩
  intro w R g Z A n K b hd hc hn t
  have e := t.dense g A.finite
  exact w.geometric b hd hc hn fun x _ => stalk_ne_bot e (A.ideal.finite_iff.mp A.finite x)

theorem CleanMaximal.theorem_2_71 (w : CleanMaximal δ) (g : IsComplexManifold R)
    (hd : ∀ x, localDim R x ≤ δ) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) :=
  Threshold.MaximalCase.theorem_2_71 (δ := δ) w.labelled g hd hi hn hc

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
