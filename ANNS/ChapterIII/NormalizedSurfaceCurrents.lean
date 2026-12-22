module

public import ANNS.ChapterIII.WeilIntegration
public import ANNS.ChapterIII.NormalCurveSource
public import ANNS.ChapterIII.DivisorCurrentExistence

/-! # ANNS III.2.96–98. Normalization suffices for all curves and all surface divisors -/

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


theorem theorem_2_96_curve (ha : AnalyticSubset R A)
    (hd : ∀ z,localDim (subspace R A) z = 1) (hp : 1 ≤ n) :
    ∃! T₀,IsIntegral h a C K A 1 T₀ :=
  of_source h a C K (CurveNormalization.source (example_2_31_i h) ha (fun z => (hd z).le))
    ha (p:=1) (by simpa only [Nat.cast_one] using hd) hp

namespace DivisorCurrent

include a in
theorem small_sources (hn : n ≤ 2) (P : Weil.Component R) : Nonempty (Source R P.val) := by
  refine ⟨CurveNormalization.source (example_2_31_i h) P.property.1 (fun z => ?_)⟩
  rw [(prime_dimension h a P).2 z]
  exact_mod_cast (show n - 1 ≤ 1 by omega)

theorem small_family (hn : n ≤ 2) : ∃ F : Family h a C K ((n-1)*2),Terms h a C K F :=
  family_of h a C K (small_sources h a hn)

theorem remark_2_98_surface_hom (hn : n ≤ 2) :
    ∃! L : Weil.Divisor R →+ StrongDual ℂ (Test h a C K ((n-1)*2)),
      ∀ D,IsDivisorIntegral h a C K D (L D) := by
  obtain ⟨_,hf⟩ := small_family h a C K hn
  exact hom_of_family h a C K hf

theorem remark_2_98_surface (hn : n ≤ 2) (D : Weil.Divisor R) :
    ∃! T₀,IsDivisorIntegral h a C K D T₀ := by
  obtain ⟨_,hl,_⟩ := remark_2_98_surface_hom h a C K hn
  exact ⟨_,hl D,fun _ hu => hu.unique (hl D)⟩

end DivisorCurrent
end Integration
end AnalyticGeometry

namespace DivisorMetric

open AnalyticGeometry.Integration.Source
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {A : Atlas X}

theorem lemma_2_139_surface (D : AnalyticGeometry.Weil.Divisor A.object) (r : A.Pure n)
    (C : Centers A.manifold (chartDim r)) (K : CompactExhaustion X) (hn : n ≤ 2) :
    ∃! T,RepresentsDivisor D r C K T := by
  simp only [represents_iff]
  exact AnalyticGeometry.Integration.DivisorCurrent.remark_2_98_surface _ _ _ _ hn D

end DivisorMetric
end ANNS.ChapterIII.ComplexGeometry
