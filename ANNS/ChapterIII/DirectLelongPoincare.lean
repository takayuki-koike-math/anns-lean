module

public import ANNS.ChapterIII.LelongPoincareManifold

/-! # ANNS III.2.98–99. The divisor homomorphism and (173) without a resolution input. -/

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

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace DivisorCurrent

theorem remark_2_98_hom_direct :
    ∃! L : Divisor R →+ StrongDual ℂ (Test h a C K ((n-1)*2)),
      ∀ D,IsDivisorIntegral h a C K D (L D) := by
  obtain ⟨_,hf⟩ := family_exists_direct h a C K
  exact hom_of_family h a C K hf

theorem remark_2_98_direct (D : Divisor R) :
    ∃! T₀, IsDivisorIntegral h a C K D T₀ := by
  obtain ⟨_,hl,_⟩ := remark_2_98_hom_direct h a C K
  exact ⟨_,hl D,fun _ hu ↦ hu.unique (hl D)⟩

end DivisorCurrent

namespace Lelong

variable (f : Sections R.space ⊤) (hf : Regular f)

/-- The Lelong–Poincaré formula for every section nonzero on each
connected component, with the integral of its divisor constructed here. -/
theorem theorem_2_99_direct :
    ∃! T₀, Formula h a C K f hf T₀ := by
  simp only [formula_iff]
  exact remark_2_98_direct h a C K _

theorem theorem_2_99_standard (hn : PureDim R n) :
    let a₀ := (pure_iff h.chart).mp hn
    ∃! T₀, Formula h a₀ (centers h a₀) (exhaustion h a₀) f hf T₀ :=
  theorem_2_99_direct h _ _ _ f hf

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
