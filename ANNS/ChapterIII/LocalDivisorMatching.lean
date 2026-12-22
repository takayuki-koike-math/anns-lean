module

public import ANNS.ChapterIII.LocalDivisorLelong

/-! # ANNS III.2.139–140. Compatibility of local currents with horizontal tests on the manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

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

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal

variable {F : Along.Family R} {P Q : Component R}

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5700

namespace LocalFormula

variable {h a C K} {q : R.space} {Ω : Opens (H n)} {g : R.space → ℂ}

open Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation
open Bidegree.MeasureCoefficients Hypersurface OneOne
open scoped Laplacian TensorProduct
variable {T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}


/-- The local version of Matches uses tests on any open subset of the chosen chart. -/
structure ReadsCurrent (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)
    (T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))) (q : R.space)
    (S : CoeffCurrent Ω) : Prop where
  target : (Ω : Set (H n)) ⊆ (a.coord q).target
  type : S ∈ Bidegree.forms (Bidegree.Current Ω) n 1 1
  action : ∀ (β : H n ≃L[ℂ] ℂ × H (n-1)) (φ : Bidegree.Test Ω)
    (w : Test h a C K ((n-1)*2)), Horizontal h a C K q (proj β) φ w →
      T₀ w = 2 * rowAction β S φ

theorem reads_iff (S : CoeffCurrent (domain h a q)) :
    ReadsCurrent h a C K T₀ q S ↔ Matches h a C K T₀ q S :=
  ⟨fun u => ⟨u.type,u.action⟩,fun u => ⟨Subset.rfl,u.type,u.action⟩⟩

theorem ReadsCurrent.unique {S S' : CoeffCurrent Ω}
    (u : ReadsCurrent h a C K T₀ q S) (v : ReadsCurrent h a C K T₀ q S') : S = S' := by
  apply rowAction_separates u.type v.type
  intro β φ
  obtain ⟨w,hw⟩ := horizontal_exists h a C K q (proj β) (split_proj β)
    φ φ.contDiff (φ.tsupport_subset.trans u.target) φ.hasCompactSupport
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
    ((u.action β φ w hw).symm.trans (v.action β φ w hw))

theorem ReadsCurrent.sub {S S' : CoeffCurrent Ω}
    {T' : StrongDual ℂ (Test h a C K ((n-1)*2))}
    (u : ReadsCurrent h a C K T₀ q S) (v : ReadsCurrent h a C K T' q S') :
    ReadsCurrent h a C K (T₀ - T') q (S - S') := by
  refine ⟨u.target,?_,fun β φ w hw => ?_⟩
  · rw [sub_eq_add_neg,← neg_one_smul ℂ S']
    apply Submodule.add_mem
    · exact u.type
    exact Submodule.smul_mem _ (-1:ℂ) v.type
  change T₀ w - T' w = _
  rw [u.action β φ w hw,v.action β φ w hw,← mul_sub,rowAction,rowAction,rowAction,
    map_sub,LinearMap.sub_apply]

theorem OnChart.matches (c : OnChart h a q F Ω g) (hf : NonvanishingGerms F)
    (ht : IsDivisorIntegral h a C K (zeroDivisor h hf) T₀) :
    ReadsCurrent h a C K T₀ q (DivisorMetric.dd Ω (realLog (localFn h a q g))) := by
  refine ⟨c.target,ddc_type _,fun β φ w hw => ?_⟩
  obtain ⟨b⟩ := projection_exists β
  rw [DivisorMetric.dd,ddc,ddc_current,rowAction_smul,rowAction_matrix β b,
    projection_log c β hf ht φ hw]
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

end LocalFormula

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
