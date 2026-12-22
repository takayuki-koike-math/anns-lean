module

public import ANNS.ChapterIII.MarkedDescentFixed

/-! # ANNS III.2.71–72. The descended center is smooth with dense complement. -/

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

open Branches
namespace Bridges

theorem Agrees.smooth (v : ℬ.Agrees Γ Y) (h : IsComplexManifold R)
    (c : ℬ.Covers Z) (a : IsClosed Z) (e : ℬ.transfer Y ⊆ Z)
    (b : Smooth T Y) : Smooth R (ℬ.transfer Y) := by
  constructor
  · apply Branches.analytic_all.mpr
    intro x
    by_cases hx : x ∈ Z
    · obtain ⟨S,i,j,u,z,rfl⟩ := c _ hx
      let _ := ℬ.first u
      apply ANNS.ChapterIII.GradientGraph.analytic_of_open (example_2_31_i h)
        (example_2_31_i (OpenRestriction.manifold i h)) i
      rw [v.preimage u]
      exact Branches.analytic_germ (analytic_preimage b.1 j) z
    have u : ℬ.transfer Y =ᶠ[𝓝 x] (∅ : Set R.space) := by
      filter_upwards [a.isOpen_compl.mem_nhds hx] with y hy
      exact iff_of_false (fun r => hy (e r)) (notMem_empty y)
    rw [setGerm_eq.mpr u]
    exact Branches.analytic_germ (empty_analytic R) x
  rintro _ ⟨S,i,j,u,z,rfl,hz⟩
  let _ := ℬ.first u
  let _ := ℬ.second u
  obtain ⟨m,r⟩ := (smooth_pull j b).2 z hz
  rw [← v.preimage u] at r
  exact ⟨m,(SmoothLocus.open_iff i _).mpr r⟩

theorem Agrees.dense (v : ℬ.Agrees Γ Y) (b : Dense Yᶜ) :
    Dense (ℬ.transfer Y)ᶜ := by
  intro x
  by_cases hx : x ∈ ℬ.transfer Y
  · obtain ⟨S,i,j,u,z,rfl,hz⟩ := hx
    let _ := ℬ.second u
    have d := dense_open j b
    rw [preimage_compl,← v.preimage u,← preimage_compl] at d
    exact closure_mono (image_preimage_subset i.val.base _)
      (image_closure_subset_closure_image i.val.base.hom.continuous ⟨z,d z,rfl⟩)
  exact subset_closure hx

end Bridges

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
