module

public import ANNS.ChapterIII.ModificationComplement
public import ANNS.ChapterIII.SmoothResolution
public import ANNS.ChapterIII.RegularComponentsTest

/-! # ANNS III.2.96. A smooth proper modification does not change the common dimension, including on exceptional components. -/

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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

theorem dimension_off (a : Over π A) {z : T.space} (hz : π.val.base z ∉ A) :
    localDim T z = localDim R (π.val.base z) := by
  let w : above π a.analytic := ⟨z,hz⟩
  have := a.open_comp
  exact (Dimension.open_eq (incl π a.analytic) w).trans
    (Dimension.open_eq (incl π a.analytic ≫ π) w).symm

theorem hits_component (a : Over π A) (g : IsComplexManifold T) (z : T.space) :
    ∃ y ∈ connectedComponent z, π.val.base y ∉ A := by
  obtain ⟨y,hy,hc⟩ := ((mem_closure_iff_frequently.mp (a.dense z)).and_eventually
    (eventually_mem_set.mpr (Principal.component_mem g z))).exists
  exact ⟨y,hc,hy⟩

theorem pure_upstairs (a : Over π A) (g : IsComplexManifold T)
    (hp : ∀ z, localDim R z = p) : PureDim T p := by
  intro z
  obtain ⟨y,hy,h⟩ := hits_component a g z
  exact (smooth_iff g.chart z).mp
    ((manifold_component g hy).trans ((dimension_off a h).trans (hp _)))

theorem pure_resolution (a : Over π A) (g : IsComplexManifold T)
    (hp : Dimension.Pure R p) : Dimension.Pure T p := by
  obtain ⟨x⟩ := hp.1
  obtain ⟨z,_⟩ := a.onto x
  exact (remark_2_41 g).mpr ⟨⟨z⟩,pure_upstairs a g hp.2⟩

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
