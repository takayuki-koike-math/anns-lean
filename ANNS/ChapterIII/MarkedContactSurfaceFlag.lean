module

public import ANNS.ChapterIII.MarkedContactSurfaceLift

/-! # ANNS III.2.71–72. Lift a chain of transverse contacts down to a surface, in arbitrary ambient dimension. -/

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

theorem SmoothFlag.adapted (v : SmoothFlag F) (g : IsComplexManifold R)
    (hd : ∀ x, localDim R x ≤ ↑(2+F.length)) (e : F ≠ [])
    (h : ∀ M ∈ F, ContactCondition g A n M) (hc : IsCompact K) :
    AdaptedResolution ∅ A (n+1) K := by
  induction v generalizing n with
  | nil => exact (e rfl).elim
  | @cons R M F w t ih =>
    have a := (h M List.mem_cons_self).contact w
    have c := CoefficientTransform.start a
    by_cases z : F = []
    · subst F
      exact a.boundary_three (simple_empty g) (by simpa using hd) hc
    obtain ⟨l,hl,d,b⟩ := contact_trace_flag g w h hd
    have j : (F.map (fun N => N.pull M.ideal.inclusionMap)) ≠ [] := by simpa using z
    apply AdaptedResolution.mono (Z := M.ideal.support) _ Subset.rfl (empty_subset _)
    apply c.lift_empty
    rw [hl]
    exact ih c.space d j b (M.ideal.presentation.closed.isProperMap.isCompact_preimage hc)

theorem SmoothFlag.adapted_powers (v : SmoothFlag F) (g : IsComplexManifold R)
    (hd : ∀ x, localDim R x ≤ ↑(2+F.length)) (e : F ≠ [])
    (h : ∀ M ∈ F, M ^ n ≤ A) (hc : IsCompact K) (hn : 0 < n) :
    AdaptedResolution ∅ A n K := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  exact v.adapted g hd e (fun M u => Or.inr (h M u)) hc

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
