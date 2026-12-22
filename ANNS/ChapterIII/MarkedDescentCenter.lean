module

public import ANNS.ChapterIII.MarkedDescentSmooth

/-! # ANNS III.2.71–72. Descent of an invariant permissible blow-up center. -/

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

variable {i₁ i₂ : S ⟶ R} {j₁ j₂ : L ⟶ T}
variable {Γ Λ : Comparisons R} {Δ₁ : Comparisons T}
variable {r₁ r₂ : R ⟶ S} {s₁ s₂ : T ⟶ L}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {Γ₀ : Comparisons S} {U₂ : Set L.space}
variable {j₀ j₃ j₄ : S ⟶ T} {l : L ⟶ R} {p₁ p₂ : L ⟶ S}
    {𝒱 : Set T.space} {Ω₁ : Set S.space} {ρ₁ ρ₂ : T ⟶ R}
variable {ℬ : Bridges R T} {ℭ : Bridges S L}

namespace Bridges

theorem Agrees.respects (v : ℬ.Agrees Γ Y) (z : Labelled T X)
    (m : ℬ.MapsInto Z X) (w : Respects T X Y) :
    Respects R Z (ℬ.transfer Y) := by
  intro ι _ B t e
  apply CompatibleCenter.of_local
  rintro _ ⟨S,i,j,u,y,rfl,hy⟩
  let _ := ℬ.first u
  let _ := ℬ.second u
  refine ⟨S,i,ℬ.first u,⟨y,rfl⟩,?_⟩
  rw [v.preimage u]
  apply z.pull_center w j (t.restrict i)
  rw [selected_inverse]
  exact (preimage_mono e).trans (m u)

theorem Aligned.descend (v : ℬ.Aligned Γ Δ₁ A D n) (h : IsComplexManifold R)
    (ht : IsComplexManifold T) (a : Γ.Keeps A) (z : Labelled T X)
    (c : ℬ.Covers (locus A.ideal (n+1))) (m : ℬ.MapsInto Z X)
    (t : Stage ρ Y) (l : AlongCenter D.ideal Y (n+1))
    (w : Respects T X Y) (p : Δ₁.Fixed Y) :
    ℬ.Agrees Γ Y ∧ Γ.Fixed (ℬ.transfer Y) ∧ Respects R Z (ℬ.transfer Y) ∧
    AlongCenter A.ideal (ℬ.transfer Y) (n+1) ∧
    ∃ (L : LocRingSpC) (π : L ⟶ R), Stage π (ℬ.transfer Y) := by
  have f := (centre_iff ht D.finite t.smooth).mp l
  have q : ℬ.Agrees Γ Y := v.agrees h a p f
  have e := v.subset f
  have s := q.smooth h c (analytic_closed (analytic_locus h A.finite _)) e t.smooth
  obtain ⟨L,π,b,_⟩ := RegularCenter.step h s (q.dense t.over.downstairs)
  exact ⟨q,q.fixed c (a.order _) e,q.respects z m w,(centre_iff h A.finite s).mpr e,L,π,b⟩

end Bridges

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
