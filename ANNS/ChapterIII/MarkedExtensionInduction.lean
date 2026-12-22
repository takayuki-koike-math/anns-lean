module

public import ANNS.ChapterIII.MarkedExtensionJoint

/-! # ANNS III.2.71–72. Remove all initial boundary labels by a finite induction. -/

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

variable {Φ : MarkedCondition}

theorem SolvesWith.more (s : Preserved Φ) (w : SolvesWith Φ ↑(d+1) k)
    (u : AdaptedMaximal d) : SolvesWith Φ ↑(d+1) (k+1) := by
  intro R Y Z K A n v p hd hc hn
  obtain ⟨M,U,t,h,b,rfl⟩ := v.split
  exact w.joint_step s (h.joint t A u hd hc hn) t h b p hd hc hn rfl rfl

theorem SolvesWith.all (s : Preserved Φ) (w : SolvesWith Φ ↑(d+1) 0)
    (u : AdaptedMaximal d) (k : ℕ) : SolvesWith Φ ↑(d+1) k := by
  induction k with
  | zero => exact w
  | succ k ih => exact ih.more s u

theorem SolvesWith.labelled (s : Preserved Φ) (w : SolvesWith Φ ↑(d+1) 0)
    (u : AdaptedMaximal d)
    (z : Labelled R Z) (p : Φ R ∅ A n) (hd : ∀ x, localDim R x ≤ ↑(d+1))
    (hc : IsCompact K) (hn : 0 < n) : AdaptedResolution Z A n K := by
  obtain ⟨k,v⟩ := BoundaryExtension.from_labelled z
  exact w.all s u k v p hd hc hn

theorem SolvesWith.simple (s : Preserved Φ) (w : SolvesWith Φ ↑(d+1) 0)
    (u : AdaptedMaximal d)
    (z : Simple R Z) (p : Φ R ∅ A n) (hd : ∀ x, localDim R x ≤ ↑(d+1))
    (hc : IsCompact K) (hn : 0 < n) : AdaptedResolution Z A n K := by
  obtain ⟨U,hU,b⟩ := Labelled.near z hc
  let i := inclusion R U
  have e : K ⊆ range i.val.base := by rw [OpenLift.incl_range]; exact hU
  have q := s.restrict p (Labelled.empty z.1.1.1) i
  rw [preimage_empty] at q
  apply AdaptedResolution.shrink i e
  apply w.labelled s u b q _ (compact_preimage_open i e hc) hn
  intro y
  rw [← Dimension.open_eq i]
  exact hd _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
