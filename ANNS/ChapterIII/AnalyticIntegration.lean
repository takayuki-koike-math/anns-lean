module

public import ANNS.ChapterIII.AnalyticIntegral

/-! # ANNS III.2.96. Theorem III.2.96 and (172). Resolution is used only to supply the proper source -/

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

theorem of_source (s : Source R A) (ha : AnalyticSubset R A)
    (hd : ∀ z, localDim (subspace R A) z = p) (hp : p ≤ n) :
    ∃! T₀, IsIntegral h a C K A p T₀ := by
  have ht := isIntegral h a C K s (s.pure hd) ha hp
  exact ⟨_,ht,fun _ hu ↦ hu.unique ht⟩

theorem theorem_2_96_smooth (ha : AnalyticSubset R A)
    (hs : IsComplexManifold (subspace R A))
    (hd : ∀ z,localDim (subspace R A) z = p) (hp : p ≤ n) :
    ∃! T₀, IsIntegral h a C K A p T₀ :=
  of_source h a C K (smooth_source hs) ha hd hp

theorem theorem_2_96_zero (ha : AnalyticSubset R A)
    (hd : ∀ z,localDim (subspace R A) z = 0) :
    ∃! T₀, IsIntegral h a C K A 0 T₀ :=
  of_source h a C K (zero_source (example_2_31_i h) ha hd) ha hd (Nat.zero_le _)

/-- General existence invokes precisely the desingularization input from III.2.72. -/
theorem theorem_2_96 (input : DesingularizationInput) (ha : AnalyticSubset R A)
    (hd : ∀ z,localDim (subspace R A) z = p) (hp : p ≤ n) :
    ∃! T₀, IsIntegral h a C K A p T₀ :=
  of_source h a C K (source_of_resolution input (example_2_31_i h) ha).some ha hd hp

theorem standard_current (input : DesingularizationInput) (hn : PureDim R n)
    (ha : AnalyticSubset R A) (hd : ∀ z,localDim (subspace R A) z = p) (hp : p ≤ n) :
    let a₀ := (pure_iff h.chart).mp hn
    ∃! T₀, IsIntegral h a₀ (centers h a₀) (exhaustion h a₀) A p T₀ :=
  theorem_2_96 h _ _ _ input ha hd hp

theorem formula_172_iff {T₀ : StrongDual ℂ (Test h a C K (p * 2))}
    (s : Source R A) (b : s.smooth.chart.atlas.Pure p)
    (ha : AnalyticSubset R A) (hp : p ≤ n) :
    s.Computes h a b C K T₀ ↔ IsIntegral h a C K A p T₀ := by
  rw [s.computes_iff h a b C K]
  exact ⟨fun e ↦ e.symm ▸ isIntegral h a C K s b ha hp,fun hu ↦ hu.eq_current s b⟩

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
