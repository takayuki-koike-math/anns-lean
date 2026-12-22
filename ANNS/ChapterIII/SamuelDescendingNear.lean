module

public import ANNS.ChapterIII.SamuelDescendingGerms

/-! # ANNS III.2.71–72. From germwise stabilization to uniform stabilization near a point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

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

open ComplexTangent
variable {H₀ : ℕ → ℕ} {p : Ω}
variable {Γ : Comparisons R}

variable {E₀ : ℕ → Set R.space} {Z₁ : Set R.space}

/-- Locally discard the components of one analytic set that miss x. -/
theorem near_components (a : IsComplexSpace R) (h : AnalyticSubset R Z₁) (x : R.space) :
    ∀ᶠ y in 𝓝 x, y ∈ Z₁ → ∃ D ∈ Components.components R Z₁, x ∈ D ∧ y ∈ D := by
  let B := {D : Components.components R Z₁ // x ∉ D.val}
  let f : B → Set R.space := fun b => b.val.val
  have l : LocallyFinite f :=
    (Components.locally_finite a h).comp_injective (g := Subtype.val) Subtype.val_injective
  have v : IsClosed (⋃ i, f i) :=
    l.isClosed_iUnion (fun i => analytic_closed i.val.property.1.1)
  have t : x ∉ ⋃ i, f i := fun e => by
    obtain ⟨i,hx⟩ := mem_iUnion.mp e
    exact i.property hx
  filter_upwards [v.isOpen_compl.eventually_mem t] with y hy
  intro e
  rw [← Components.cover a h] at e
  obtain ⟨D,hD,g⟩ := mem_sUnion.mp e
  exact ⟨D,hD,Classical.byContradiction fun r => hy (mem_iUnion.mpr ⟨⟨⟨D,hD⟩,r⟩,g⟩),g⟩

theorem stable_near (a : IsComplexSpace R) (h : ∀ i, AnalyticSubset R (E₀ i))
    (t₀ : Antitone E₀) (x : R.space) :
    ∃ k, ∀ᶠ y in 𝓝 x, y ∈ E₀ k → ∀ i, y ∈ E₀ i := by
  obtain ⟨k,b⟩ := stable_germ a h t₀ x
  refine ⟨k,?_⟩
  filter_upwards [near_components a (h k) x] with y hy
  intro t i
  obtain ⟨D,hD,hx,g⟩ := hy t
  rcases le_total i k with l | l
  · exact t₀ l t
  have e : D ⊆ E₀ i := hD.1.2.1.identity a hD.1.1 (h i) hx
    ((b i l).mono fun _ u => fun v => u.mp (hD.1.2.2 v))
  exact e g

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
