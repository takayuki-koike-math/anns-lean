module

public import ANNS.ChapterIII.IntegrationCharacterization
public import ANNS.ChapterIII.IntegrationMeasures

/-! # ANNS III.2.96. The integration current and its uniqueness without an existence theorem for resolutions -/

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

/-- The first field contains the equality of integrals and absolute convergence,
not just a choice of abstract functional. -/
structure IsIntegral (A : Set R.space) (p : ℕ) (T₀ : StrongDual ℂ (Test h a C K (p * 2))) :
    Prop where
  formula : ∃ (s : Source R A) (b : s.smooth.chart.atlas.Pure p),s.Computes h a b C K T₀
  closed : Closed h a C K (p * 2) T₀
  bidegree : PureCurrent h a C K (n-p) (n-p) (p * 2) T₀
  positive : PositiveCurrent h a C K p T₀
  weak : ∀ f : Test h a C K (p * 2),Weak h a C p f.val → 0 ≤ T₀ f
  measures : MeasureCoefficients h a C K (regularPart R A) (p * 2) T₀
  support : supportedOn h a C K A (p * 2) T₀
  compact : IsCompact A → compactSupport h a C K (p * 2) T₀

theorem isIntegral (s : Source R A) (b : s.smooth.chart.atlas.Pure p)
    (ha : AnalyticSubset R A) (hp : p ≤ n) :
    IsIntegral h a C K A p (s.current h a b C K) :=
  ⟨⟨s,b,(s.computes_iff h a b C K _).mpr rfl⟩,
    s.current_closed h a b C K,s.current_type h a b C K hp,s.current_positive h a b C K,
    s.current_weak h a b C K hp,s.measure_coefficients h a b C K,
    s.support_subset h a b C K ha,s.current_compact h a b C K ha⟩

variable {h a C K}
  {T₀ T₁ : StrongDual ℂ (Test h a C K (p * 2))}

theorem IsIntegral.eq_current (ht : IsIntegral h a C K A p T₀)
    (s : Source R A) (b : s.smooth.chart.atlas.Pure p) :
    T₀ = s.current h a b C K := by
  obtain ⟨u,c,hu⟩ := ht.formula
  exact ((u.computes_iff h a c C K _).mp hu).trans (u.current_unique h a c C K s b)

theorem IsIntegral.unique (ht : IsIntegral h a C K A p T₀) (hu : IsIntegral h a C K A p T₁) :
    T₀ = T₁ := by
  obtain ⟨u,c,_⟩ := ht.formula
  exact (ht.eq_current u c).trans (hu.eq_current u c).symm

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
