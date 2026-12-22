module

public import ANNS.ChapterIII.MarkedFixedExtensionContact
public import ANNS.ChapterIII.MarkedAdaptedSurface

/-! # ANNS III.2.71–72. All isolated points of the surface cosupport form a single smooth discrete center. -/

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
open Branches
variable {U₁ : Set R.space}

theorem smooth_closed_part (w : Smooth R Z) (c : IsClosed Z₀) (h : Z₀ ⊆ Z)
    (e : ∀ x ∈ Z₀, Z =ᶠ[𝓝 x] Z₀) : Smooth R Z₀ := by
  constructor
  · apply Branches.analytic_all.mpr
    intro x
    by_cases hx : x ∈ Z₀
    · rw [← setGerm_eq.mpr (e x hx)]
      exact Branches.analytic_germ w.1 x
    have v : Z₀ =ᶠ[𝓝 x] (∅ : Set R.space) := by
      filter_upwards [c.isOpen_compl.mem_nhds hx] with y hy
      exact iff_of_false hy (notMem_empty y)
    rw [setGerm_eq.mpr v]
    exact Branches.analytic_germ (empty_analytic R) x
  intro x hx
  obtain ⟨k,hk⟩ := w.2 x (h hx)
  exact ⟨k,(SmoothLocus.congr (e x hx)).mp hk⟩

theorem higher_near (g : IsComplexManifold R) (w : Smooth R Z)
    (hd : localDim R x ≤ 2) (he : Dense Zᶜ) (hx : x ∈ higher R Z) :
    Z =ᶠ[𝓝 x] higher R Z := by
  filter_upwards [(higher_point g w hd he hx).2] with y hy
  exact ⟨fun h => (show y = x from hy.mp h).symm ▸ hx,fun h => h.1⟩

theorem higher_discrete (g : IsComplexManifold R) (w : Smooth R Z)
    (hd : ∀ x, localDim R x ≤ 2) (he : Dense Zᶜ) :
    _root_.IsDiscrete (higher R Z) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨U,v,t,hU⟩ := mem_nhds_iff.mp (higher_point g w (hd x) he hx).2
  exact ⟨U,t,Subset.antisymm (fun _ h => (v h.1).mp h.2.1)
    (singleton_subset_iff.mpr ⟨hU,hx⟩)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
