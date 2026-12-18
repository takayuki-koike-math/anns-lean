module

public import ANNS.ChapterIII.DivisorPullDense
public import ANNS.ChapterIII.ContinuousSectionValues

/-! # ANNS III.2.68. Injectivity of the map on local rings for an open map to a reduced analytic space -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Puncture

open Dimension
open scoped ENat

theorem germ_zero_iff (h : IsComplexSpace R) (hr : Reduced R) (hx : x ∈ U)
    (s : Sections R.space U) :
    germAt R hx s = 0 ↔ ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, R.value (U := U) ⟨y,hy⟩ s = 0 := by
  have := hr x
  rw [← isNilpotent_iff_eq_zero,← Reduction.mem_nil,Reduction.nil_eq h,vanishing_germ]
  simp

open Cartier.Pullback

theorem sharp_injective (h : IsComplexSpace R) (hr : Reduced R)
    (k : IsComplexSpace T) (kt : Reduced T) {φ : T ⟶ R} (hf : IsOpenMap φ.val.base)
    (y : T.space) : Function.Injective (sharp φ y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a he
  obtain ⟨V,hv,s,rfl⟩ := R.space.presheaf.exists_germ_eq a
  apply (germ_zero_iff h hr hv s).mpr
  have h0 : germAt T (show y ∈ pre φ V from hv) (φ.val.c.app (op V) s) = 0 :=
    (PresheafedSpace.stalkMap_germ_apply φ.val.toHom V y hv s).symm.trans he
  have e := (germ_zero_iff k kt _ _).mp h0
  filter_upwards [hf.image_mem_nhds e] with z hz
  obtain ⟨w,hw,rfl⟩ := hz
  intro hu
  exact (LocRingSpC.remark_3_95 φ (V := V) ⟨w,hu⟩ s).symm.trans (hw hu)

end Puncture

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
