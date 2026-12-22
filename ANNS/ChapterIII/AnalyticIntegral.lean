module

public import ANNS.ChapterIII.RegularProperFormula
public import ANNS.ChapterIII.RegularSourceDimension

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

/-- The absolutely convergent integral on the regular locus in (172),
together with its geometric properties. -/
structure IsIntegral (A : Set R.space) (p : ℕ) (T₀ : StrongDual ℂ (Test h a C K (p * 2))) :
    Prop where
  formula : ∃ (ha : AnalyticSubset R A) (hp : ∀ z,localDim (subspace R A) z = p),
    RegularIntegration.Formula h a C K ha hp T₀
  closed : Closed h a C K (p * 2) T₀
  bidegree : PureCurrent h a C K (n-p) (n-p) (p * 2) T₀
  positive : PositiveCurrent h a C K p T₀
  weak : ∀ f : Test h a C K (p * 2),Weak h a C p f.val → 0 ≤ T₀ f
  measures : MeasureCoefficients h a C K (regularPart R A) (p * 2) T₀
  support : supportedOn h a C K A (p * 2) T₀
  compact : IsCompact A → compactSupport h a C K (p * 2) T₀

variable {h a C K}
  {T₀ T₁ : StrongDual ℂ (Test h a C K (p * 2))}

theorem IsIntegral.of_regular (ht : RegularIntegration.IsRegularIntegral h a C K A p T₀) :
    IsIntegral h a C K A p T₀ :=
  ⟨ht.formula,ht.closed,ht.bidegree,ht.positive,ht.weak,ht.measures,ht.support,ht.compact⟩

theorem IsIntegral.toRegular (ht : IsIntegral h a C K A p T₀) :
    RegularIntegration.IsRegularIntegral h a C K A p T₀ := by
  refine ⟨ht.formula,ht.closed,ht.bidegree,ht.positive,ht.weak,ht.measures,?_,
    ht.support,ht.compact⟩
  obtain ⟨ha,hp,he⟩ := ht.formula
  rw [(RegularIntegration.formula_iff h a C K ha hp T₀).mp he]
  exact (RegularIntegration.regularParam (example_2_31_i h) ha).regular_support h a
    (RegularIntegration.regular_pure (example_2_31_i h) ha hp) C K ha hp

theorem isIntegral_iff_regular :
    IsIntegral h a C K A p T₀ ↔ RegularIntegration.IsRegularIntegral h a C K A p T₀ :=
  ⟨IsIntegral.toRegular,IsIntegral.of_regular⟩

theorem IsIntegral.eq_current (ht : IsIntegral h a C K A p T₀)
    (s : Source R A) (b : s.smooth.chart.atlas.Pure p) :
    T₀ = s.current h a b C K :=
  ht.toRegular.eq_current s b

theorem IsIntegral.unique (ht : IsIntegral h a C K A p T₀) (hu : IsIntegral h a C K A p T₁) :
    T₀ = T₁ :=
  ht.toRegular.unique hu.toRegular

variable (h a C K)

theorem isIntegral (s : Source R A) (b : s.smooth.chart.atlas.Pure p)
    (ha : AnalyticSubset R A) (hp : p ≤ n) :
    IsIntegral h a C K A p (s.current h a b C K) := by
  have hd := RegularIntegration.pure_downstairs s h b ha
  rw [RegularIntegration.source_eq_integral s h a b C K ha hd]
  exact IsIntegral.of_regular (RegularIntegration.regular_integral h a C K ha hd hp)

theorem theorem_2_96_direct (ha : AnalyticSubset R A)
    (hd : ∀ z, localDim (subspace R A) z = p) (hp : p ≤ n) :
    ∃! T₀, IsIntegral h a C K A p T₀ := by
  simp_rw [isIntegral_iff_regular]
  exact RegularIntegration.theorem_2_96 h a C K ha hd hp

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
