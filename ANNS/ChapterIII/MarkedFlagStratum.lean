module

public import ANNS.ChapterIII.MarkedFlagPrefix

/-! # ANNS III.2.71–72. The reduced ideal of a crossing stratum is the sum of the branch ideals -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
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

open Monomial

variable {ℱ : ι → Set R.space} {c : Finset ι} {L₀ : List ι}
attribute [local instance] Adapted.Form.immersion

theorem aligned_ideals (a : Aligned ℱ c x m d) :
    (vanishing (model a.chart.domain) (a.chart.map.val.base ⁻¹' stratum ℱ c)).atPoint
      a.chart.center =
      ⨆ i : c, (vanishing (model a.chart.domain)
        (a.chart.map.val.base ⁻¹' ℱ i.val)).atPoint a.chart.center := by
  let p := a.chart.center
  have h : p ∈ flat a.chart.domain (normalSlots m d) := by
    rw [← pre_flat a.chart,mem_preimage,a.chart.here]
    exact a.center
  have e (i : c) : (vanishing (model a.chart.domain)
      (a.chart.map.val.base ⁻¹' ℱ i.val)).atPoint p =
      Ideal.span {parameter p (normalSlots m d (a.index i))} := by
    have t : a.chart.map.val.base ⁻¹' ℱ i.val = plane a.chart.domain
        (normalSlots m d (a.index i)) := Set.ext (a.chosen i)
    rw [t,plane_ideal,parameter,h (a.index i),map_zero,sub_zero]
  rw [pre_flat,flat_ideal p h]
  refine Eq.trans ?_ (iSup_congr e).symm
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := a.index.surjective j
    exact le_iSup (fun i => Ideal.span {parameter p (normalSlots m d (a.index i))}) i
      (Ideal.mem_span_singleton_self _)
  apply iSup_le
  intro i
  rw [Ideal.span_singleton_le_iff_mem]
  exact Ideal.subset_span ⟨a.index i,rfl⟩

theorem stratum_ideal (v : Boundary ℱ) (hx : x ∈ stratum ℱ c) :
    (vanishing R (stratum ℱ c)).atPoint x =
      ⨆ i : c, (vanishing R (ℱ i.val)).atPoint x := by
  obtain ⟨m,⟨a⟩⟩ := v.align hx rfl
  rw [← a.chart.here]
  apply (Function.LeftInverse.injective (g := Ideal.comap (Pullback.sharp a.chart.map a.chart.center))
    (fun J => J.comap_map_of_bijective _ (openStalk a.chart.map a.chart.center).bijective))
  rw [Ideal.map_iSup]
  have w := aligned_ideals a
  simp only [← IdentityGluing.vanishing_pull,extended_stalk] at w
  exact w

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
