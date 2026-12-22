module

public import ANNS.ChapterIII.MarkedHypersurfaceStrictExceptional

/-! # ANNS III.2.71–72. At maximum order the support of a controlled hypersurface transform is strict. -/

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

open Reduction
open SurfaceDescent.Curve SurfaceDescent
open scoped ENat
variable {A B : FiniteIdeal R} {D E : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space} {K Z₀ : Set R.space}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
open Dimension
open PointPrincipal
open Components
open Branches

/-- At maximal order the controlled transform of a principal ideal has
exactly the strict support. Multiplicities are allowed. -/
theorem strict_at_maximum (h : IsComplexManifold R) (v : Modules.Invertible A.ideal.asModule)
    (b : Stage π Z) (hn : 0 < n) (w : MaximalOrder A.ideal n)
    (a : AlongCenter A.ideal Z n) :
    strict π Z A.ideal.support = (A.up b a).ideal.support := by
  let B := A.up b a
  have q : strict π Z A.ideal.support = closure (B.ideal.support \ π.val.base ⁻¹' Z) := by
    rw [strict,preimage_sdiff,a.zero_set A.finite b hn]
    congr 1
    ext y
    exact ⟨fun u => ⟨u.1.resolve_left u.2,u.2⟩,fun u => ⟨Or.inr u.1,u.2⟩⟩
  rw [q]
  refine (closure_minimal sdiff_subset B.ideal.closed).antisymm ?_
  intro y hy
  by_contra ne
  have e : ∀ᶠ z in 𝓝 y, z ∈ B.ideal.support → z ∈ π.val.base ⁻¹' Z := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ne] with z hz ht
    exact Classical.byContradiction fun hx => hz (subset_closure ⟨ht,hx⟩)
  have u : Modules.Invertible B.ideal.asModule := a.invertible h b v
  exact no_exceptional h b w a (e.self_of_nhds hy) (across_exceptional (D := B) h b u hy e)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
