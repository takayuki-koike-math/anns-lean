module

public import ANNS.ChapterIII.RowPositiveCurrent

/-! # ANNS III.2.103. From the minimum on the entire prime to local row inequalities at every point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Siu

open Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Weil (Component)
open ManifoldExteriorDerivative Atlas.Potential
open Integration.DivisorCurrent (Family Terms)
open scoped Manifold

open Integration.Lelong

variable {h a C K}
    {F G : Family h a C K ((n-1)*2)} {w v : Component R → ℝ}
    {U₀ V₀ W₀ : Current h a C K} {P Q : Component R}
variable {S S' : Global h.chart.atlas} {c : ℝ}


theorem Represents.removed_rows (hs : Represents h a C K U₀ S)
    (hn : 0 < n) (ht : IsIntegral h a C K P.val (n-1) W₀)
    (hc : 0 ≤ c) (hl : c < divisorial h S P) :
    LocallyRowPositive h a C K (U₀ - (c:ℂ) • W₀) := by
  obtain ⟨p,rfl,hp⟩ := hs
  intro x
  obtain ⟨U,hx,u,hu⟩ := cuts_near h P x
  let V := U ⊓ p.domain x
  let d : Chart R.space := ⟨n,a.coord x⟩
  have hi : V ≤ U := inf_le_left
  have hj : V ≤ p.domain x := inf_le_right
  refine ⟨V,⟨hx,p.center x⟩,?_⟩
  exact row_difference ((hp x).mono (region_le d hj))
    ((hu.displays ht x).mono (region_le d hi))
    ((hu.analytic a x).mono (region_le d hi))
    (((hu.valid a).local (a.admitted x)).mono (region_le d hi)) hc
    (fun β ↦ hu.enough β ht hn p hl hi hj)

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
