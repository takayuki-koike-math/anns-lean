module

public import ANNS.ChapterIII.ChangeGenerators

/-! # ANNS III.2.104. Common zero set and a two-sided bound in the extended and ordinary senses -/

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

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal ManifoldExteriorDerivative Plurisubharmonic Plurisubharmonic.Representation

open Plurisubharmonic.LelongNumber
variable {h a C K} {f : Sections R.space ⊤} {q : R.space}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {s : ι → Sections R.space U} {v : ι → R.space → ℂ}

variable {t : κ → Sections R.space V} {w : κ → R.space → ℂ}

theorem SystemValues.difference (hs : SystemValues (R := R) s v) (ht : SystemValues (R := R) t w)
    (a : h.chart.atlas.Pure n) (hx : x ∈ U) (hy : x ∈ V)
    (he : germIdealOf (R := R) s hx = germIdealOf (R := R) t hy) :
    ∃ M : ℝ,0 ≤ M ∧ ∀ᶠ y in 𝓝 x, ((∀ i,v i y = 0) ↔ ∀ j,w j y = 0) ∧
        |realValue (system v) y - realValue (system w) y| ≤ M := by
  obtain ⟨_,M,hp,hb⟩ := hs.change (h := h) ht a hx hy he
  refine ⟨M,hp,?_⟩
  filter_upwards [hb] with y hy'
  rw [← system_pole,← system_pole,realValue,realValue]
  cases h₁ : system v y <;> cases h₂ : system w y <;>
    simp [h₁,h₂,← WithBot.coe_add,abs_le] at hy' ⊢
  all_goals first | exact hp | constructor <;> linarith [hy'.1,hy'.2]

omit [Fintype ι] in
theorem le_min_iff (hx : x ∈ U) :
    (k:ℕ∞) ≤ orderMin (R := R) s hx ↔
      germIdealOf (R := R) s hx ≤ IsLocalRing.maximalIdeal (LocalRing R x) ^ k := by
  simp only [orderMin,le_iInf_iff,le_pointOrder,germIdealOf,Ideal.span_le,range_subset_iff]
  rfl

omit [Fintype ι] [Fintype κ] in
theorem min_independent (hx : x ∈ U) (hy : x ∈ V)
    (he : germIdealOf (R := R) s hx = germIdealOf (R := R) t hy) :
    orderMin (R := R) s hx = orderMin (R := R) t hy := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro k
  rw [le_min_iff,le_min_iff,he]

omit [Fintype ι] in
theorem min_finite (h : IsComplexManifold R) (hx : x ∈ U) :
    orderMin (R := R) s hx ≠ ⊤ ↔ ∃ i,germAt R hx (s i) ≠ 0 := by
  simp only [orderMin,iInf_eq_top,pointOrder_top h,ne_eq,not_forall]

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
