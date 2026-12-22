module

public import ANNS.ChapterIII.MarkedBoundOpen

/-! # ANNS III.2.71–72. Combining local stopping bounds on a compact set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
variable {K : Set R.space}
open OpenRestriction

namespace FullBound

theorem near (v : FullBound A n K k) (hx : K ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, FullBound A n {y} k :=
  Filter.eventually_of_mem hx (points.mp v)

theorem near_open (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (v : FullBound (A.pull i) n W k) {z : S.space} (hz : W ∈ 𝓝 z) :
    ∀ᶠ y in 𝓝 (i.val.base z), FullBound A n {y} k := by
  apply (of_open i v).near
  obtain ⟨U,hu,t,e⟩ := mem_nhds_iff.mp hz
  exact mem_of_superset (((embedding i).isOpenMap _ t).mem_nhds (mem_image_of_mem _ e))
    (image_mono hu)

theorem compact (g : IsComplexManifold R) (hc : IsCompact K)
    (v : ∀ x ∈ K, ∃ k, ∀ᶠ y in 𝓝 x, FullBound A n {y} k) :
    ∃ k, FullBound A n K k := by
  let U (k : ℕ) := interior {x : R.space | FullBound A n {x} k}
  have h : Monotone U :=
    fun _ _ e => interior_mono fun _ hx => increase g hx e
  have s : K ⊆ ⋃ k, U k := by
    intro x hx
    obtain ⟨k,t⟩ := v x hx
    exact mem_iUnion.mpr ⟨k,mem_interior_iff_mem_nhds.mpr t⟩
  obtain ⟨k,hk⟩ := hc.elim_directed_cover U (fun _ => isOpen_interior) s h.directed_le
  exact ⟨k,points.mpr fun _ hx => interior_subset (hk hx)⟩

theorem near_off (g : IsComplexManifold R) (hx : x ∉ locus A.ideal n) :
    ∀ᶠ y in 𝓝 x, FullBound A n {y} 0 := by
  apply near (K := (locus A.ideal n)ᶜ)
  · exact zero_iff.mpr (by rw [compl_compl])
  exact (analytic_closed (analytic_locus g A.finite n)).isOpen_compl.mem_nhds hx

end FullBound

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
