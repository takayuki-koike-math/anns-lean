module

public import ANNS.ChapterIII.MarkedHypersurfaceStrictPrime

/-! # ANNS III.2.71–72. An effective hypersurface locally contained in the exceptional divisor has that divisor as a factor. -/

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

theorem exceptional_prime (h : IsComplexManifold R) (b : Stage π Z)
    (hy : π.val.base y ∈ Z) : ((exceptional π Z).atPoint y).IsPrime := by
  obtain ⟨n,t⟩ := (RegularCenter.smooth h b).2 y hy
  have e := t.prime
  rw [germIdeal_eq] at e
  rw [exceptional_reduced b h]
  exact e

theorem across_exceptional (h : IsComplexManifold R) (b : Stage π Z)
    (w : Modules.Invertible D.ideal.asModule) (hy : y ∈ D.ideal.support)
    (e : ∀ᶠ z in 𝓝 y, z ∈ D.ideal.support → z ∈ π.val.base ⁻¹' Z) :
    D.atPoint y ≤ (exceptional π Z).atPoint y := by
  have hz : π.val.base y ∈ Z := e.self_of_nhds hy
  have k := RegularCenter.manifold h b
  let _ := ((corollary_2_5 k).2 y).2.1
  obtain ⟨s,_,hs⟩ := (line_iff.mpr (exceptional_invertible b)).generator y
  obtain ⟨v,_,hv⟩ := (line_iff.mpr w).generator y
  have u : (exceptional π Z).atPoint y ≠ ⊥ :=
    fun l => (exceptional_order h b hz).sharp (l.le.trans bot_le)
  apply principal_below_prime (exceptional_prime h b hz) u ⟨⟨s,hs⟩⟩ ⟨⟨v,hv⟩⟩
    (D.ideal.mem_support.mp hy)
  have hi := coherent_of_invertible (example_2_31_i k) w
  change _ ≤ (D.ideal.atPoint y).radical
  rw [exceptional_reduced b h,← radical_stalk,← theorem_2_37_sheaf (example_2_31_i k) D.ideal hi]
  exact vanishing_le e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
