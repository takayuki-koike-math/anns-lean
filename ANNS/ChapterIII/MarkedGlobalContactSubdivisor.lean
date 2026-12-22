module

public import ANNS.ChapterIII.MarkedGlobalContactClean

/-! # ANNS III.2.71–72. A hypersurface contained in a simple normal crossings divisor is itself simple. -/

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

theorem simple_subdivisor (z : Simple R Z) (w : Hypersurface R W₀) (v : W₀ ⊆ Z) :
    Simple R W₀ := by
  refine ⟨⟨w,?_⟩,?_⟩
  · intro x hx
    obtain ⟨U,ι,h,c,hU,b⟩ := Divisorial.window w (isCompact_singleton (x := x))
    have d := Divisorial.boundary z c (fun i => (b.contained i).trans v)
    have t := hU (mem_singleton x)
    apply normal_congr (d.normalAt ((b.selected_eq w x t).mpr hx))
    filter_upwards [U.isOpen.mem_nhds t] with y hy
    exact b.selected_eq w y hy
  intro F h
  obtain ⟨L,a,f,_⟩ := Divisorial.supported_divisor w
  have g : F ∈ Components.components R (Weil.support L) := f.symm ▸ h
  obtain ⟨P,_,rfl⟩ := (Crossings.component_iff w.1 a).mp g
  exact z.2 _ (Divisorial.is_component z.1.1 P (h.1.2.2.trans v))

theorem simple_part (z : Simple R Z) (w : Modules.Invertible A.ideal.asModule)
    (v : A.ideal.support ⊆ Z) : Simple R A.ideal.support :=
  simple_subdivisor z (support_of_invertible z.1.1.1 w) v

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
