module

public import ANNS.ChapterIII.MarkedInvariantMarkResidual
public import ANNS.ChapterIII.MarkedAdaptedReduction

/-! # ANNS III.2.71–72. The compact marked problem and the map to the existing log resolution interface. -/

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
variable {Γ₀ : Comparisons S}
variable {𝒟 : σ → Set R.space} {α : Type} {𝒜 : α → Set R.space}
attribute [local instance] Axes.immersion
open Threshold
variable {u : ι → ℕ} {E₀ : Faces ι}

namespace EquivariantMaximal

theorem marked (w : EquivariantMaximal δ) (l : Γ.Generated)
    (z : FixedBoundary Γ Z) (v : Γ.Keeps A) (hd : ∀ x, localDim R x ≤ δ)
    (hc : IsCompact K) (hn : 0 < n) (a : ∀ x ∈ K, A.atPoint x ≠ ⊥) :
    EquivariantResolution Γ Z A n K := by
  have g := z.labelled.simple.1.1.1
  obtain ⟨d,hK⟩ := bounded_near g A.finite hc a
  let U : Opens R.space := ⟨_,(analytic_closed (analytic_locus g A.finite (d+1))).isOpen_compl⟩
  let i := inclusion R U
  have e : K ⊆ range i.val.base := by rw [OpenLift.incl_range]; exact hK
  have t : MaximalOrder (A.pull i).ideal d := (MaximalOrder.restrict_iff U).mpr Subset.rfl
  apply EquivariantResolution.shrink i e
  apply bounded w (l.chart i) (z.pull l i) (v.pull l (.chart i)) _
    (compact_preimage_open i e hc) hn t
  intro y
  rw [← Dimension.open_eq i]
  exact hd _

theorem all_dimensions (w : ∀ d : ℕ, EquivariantMaximal d) : EquivariantMaximal ⊤ := by
  intro R Γ Z A n K l z v _ hc hn a
  obtain ⟨d,U,hU,hd⟩ := Threshold.compact_dimension z.labelled.simple.1.1.1 hc
  let i := inclusion R U
  have e : K ⊆ range i.val.base := by rw [OpenLift.incl_range]; exact hU
  exact .shrink i e (w d (l.chart i) (z.pull l i) (v.pull l (.chart i)) hd
    (compact_preimage_open i e hc) hn (a.pull i))

theorem adapted (w : EquivariantMaximal δ) : AdaptedMaximal δ := by
  rintro R Z A n K ⟨ι,h,D,b,rfl⟩ hd hc hn a
  exact (w (Comparisons.generated_matching A D)
    ⟨ι,h,D,b,Comparisons.labels_matching A D,rfl⟩
    (Comparisons.keeps_matching A D) hd hc hn a).adapted

end EquivariantMaximal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
