module

public import ANNS.ChapterIII.MarkedHypersurfaceAlone

/-! # ANNS III.2.71–72. A threefold order drop at a point through compatible centers only. -/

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

variable {W₁ W₂ V₂ : Set S.space} {f : M.ideal.object ⟶ S} {u : T ⟶ S}
    {U₂ : Set T.space} {s₁ : S ⟶ R}

theorem CoefficientTransform.adapted_at (c : CoefficientTransform A n M C)
    (w : AdaptedMaximal d) (hd : localDim R x ≤ ↑(d+1)) :
    AdaptedResolution M.ideal.support A (n+1) {x} := by
  obtain ⟨U,hu,t⟩ := local_dim_open c.manifold hd
  let i := inclusion R U
  have e : ({x} : Set R.space) ⊆ range i.val.base :=
    singleton_subset_iff.mpr ⟨⟨x,hu⟩,rfl⟩
  apply AdaptedResolution.shrink i e
  rw [← FiniteIdeal.support_pull]
  apply (c.restrict i).adapted_contact w _ (compact_preimage_open i e isCompact_singleton)
  intro y
  rw [← Dimension.open_eq i]
  exact t _ y.property

theorem adapted_point (g : IsComplexManifold R) (w : AdaptedMaximal d)
    (hd : localDim R x ≤ ↑(d+1)) (o : HasOrder (A.atPoint x) (n+1)) :
    AdaptedResolution ∅ A (n+1) {x} := by
  have o' : HasOrder (A.atPoint x) (1+n) := Nat.add_comm n 1 ▸ o
  obtain ⟨T,i,hi,N,y,rfl,c,_⟩ := local_contact g (A := A) (x := x) (n := n) o'
  have e : localDim T y ≤ ↑(d+1) := by rw [← Dimension.open_eq i]; exact hd
  apply AdaptedResolution.shrink i (singleton_subset_iff.mpr (mem_range_self _))
  rw [preimage_empty]
  apply ((CoefficientTransform.start c).adapted_at w e).mono _ (empty_subset _)
  intro z h
  exact (embedding i).injective (show i.val.base z = i.val.base y from h)

theorem adapted_point_three (g : IsComplexManifold R)
    (hd : localDim R x ≤ 3) (o : HasOrder (A.atPoint x) (n+1)) :
    AdaptedResolution ∅ A (n+1) {x} := by
  apply adapted_point (d := 2) g _ _ o
  · rw [show ((2 : ℕ) : Dimension.Value) = 2 by simp]
    exact adapted_two
  simpa using hd

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
