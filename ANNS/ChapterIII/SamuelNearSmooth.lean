module

public import ANNS.ChapterIII.SamuelNearBlow

/-! # ANNS III.2.71–72. Finite smoothing near every compact set of an abstract reduced complex space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1110000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart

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

open SurfaceDescent.Curve SurfaceDescent OpenRestriction PointPrincipal
open Monomial Monomial.Separation Reduction Parallel
open MinimalAmbient
open scoped ENat
variable {A B : FiniteIdeal R} {D : FiniteIdeal T} {G : FiniteIdeal S}
variable {Γ : Comparisons R} {p₀ : A.carrierSpace ⟶ T}
variable {X Y : Set T.space} {K W : Set R.space} {M : Set S.space}
variable {i : S ⟶ R} {j : L ⟶ T} {c : T ⟶ R} {q : S ⟶ L} {l : L ⟶ R}
variable {α : S ⟶ R} {β : L ⟶ T} {O : LocRingSpC} {η : O ⟶ R}

def Bound (n : ℕ) : Prop :=
  ∀ {T : LocRingSpC} {X : Set T.space}, IsComplexSpace T → Reduced T → IsCompact X →
    (∀ y ∈ X ∩ singular T, EmbeddingAtMost T y n) → Near T X

theorem descend (a : Bound n) (r : Lowering Γ A K) :
    ∀ {T : LocRingSpC} {X : Set T.space} {p : A.carrierSpace ⟶ T},
      Cover Γ A n K p X → Near T X := by
  induction r with
  | @finish R Γ A K e =>
    intro T X p u
    exact a u.target u.reduced u.subsetCompact (u.cleared e)
  | @shrink R S Γ A K i hi e _ ih =>
    intro T X p u
    obtain ⟨q,t⟩ := u.chart i e
    exact ih t
  | @blow R S Γ A K Z α b r w _ ih =>
    intro T X p u
    obtain ⟨L,j,q,hj,l,f,v⟩ := u.prepare
    obtain ⟨G,o,V,g,s,t,c⟩ := v.blow f b r w
    exact ((ih c).stage s (t.trans inter_subset_left)).open_part l

theorem bounded (n : ℕ) : Bound n := by
  induction n with
  | zero =>
    intro T X h hr k b
    apply Near.regular h hr
    intro x hx
    by_contra e
    exact e (EmbeddingAtMost.regular_zero h hr (b x ⟨hx,e⟩))
  | succ n ih =>
    intro T X h hr k b
    obtain ⟨R,A,p,K,u⟩ := start h hr k b
    exact descend ih (Samuel.strong_lowering u.size u.compact) u

theorem smoothed (h : IsComplexSpace R) (hr : Reduced R) (k : IsCompact K) :
    Near R K := by
  obtain ⟨n,b⟩ := EmbeddingAtMost.compact h hr (k.inter_right (singular_closed R))
  exact bounded n h hr k b

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart
