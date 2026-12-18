module

public import ANNS.ChapterIII.OrdersOfVanishing

/-! # ANNS III.2.64. The zero set of nonzero local equations has pure codimension one -/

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

namespace Principal

open AnalyticGeometry.Codimension LocalEquation Along Dimension
open scoped ENat

variable {F G : Family R}

/-- Local equations for an effective Cartier divisor on a manifold. -/
def NonvanishingGerms (F : Family R) : Prop := ∀ x, F.germ x ≠ 0

theorem zeros_germ (h : IsComplexSpace R) (F : Family R) (x : R.space) :
    setGerm R x (zeros F) = zeroGerm h (Ideal.span {F.germ x}) := by
  obtain ⟨U,hx,f,hf⟩ := F.local_eq x
  have he : Ideal.span {F.germ x} = generatedAt (R := R) (fun _ : Fin 1 ↦ f) hx := by
    rw [generatedAt,Set.range_const]
    rw [le_antisymm_iff,Ideal.span_singleton_le_span_singleton,Ideal.span_singleton_le_span_singleton]
    exact ⟨(hf ⟨x,hx⟩).symm.dvd,(hf ⟨x,hx⟩).dvd⟩
  rw [he,zeroGerm_eq,setGerm_eq]
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  rw [zeros_iff _ hy,value_zero_iff hf ⟨_,hy⟩]
  simp

theorem zeros_ideal (h : IsComplexSpace R) (F : Family R) (x : R.space) :
    (vanishing R (zeros F)).atPoint x = (Ideal.span {F.germ x}).radical := by
  rw [← germIdeal_eq,zeros_germ h,theorem_2_37]

theorem zeros_hypersurface (h : IsComplexManifold R) (hf : NonvanishingGerms F) :
    Hypersurface R (zeros F) := by
  refine ⟨h,analytic_zeros F,fun x hx ↦ ?_⟩
  have hs := example_2_31_i h
  have e := hypersurface_germ hs (h.chart.at_dimension x) (F.germ x) (hf x)
    ((R.germValue_eq_zero _ _).mpr hx)
  rw [← zeros_germ,← local_modeled,← cast_ambient hs,← cast_inside hs (analytic_zeros F) hx] at e
  have en : Codimension.inside R (zeros F) x + 1 = ambient R x := by exact_mod_cast e
  rw [atPoint,← en,Nat.add_sub_cancel_left]

theorem prime_component (h : IsComplexManifold R) (hf : NonvanishingGerms F)
    (hc : A ∈ Components.components R (zeros F)) : Weil.IsPrimeDivisor R A :=
  Weil.component_prime (example_2_31_i h) (Weil.constant_manifold h)
    (analytic_zeros F) (zeros_hypersurface h hf).2.2 hc

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
