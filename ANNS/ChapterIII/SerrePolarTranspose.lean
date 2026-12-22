module

public import ANNS.ChapterIII.SerreStagePolarLift

/-! # ANNS III.2.132. Transfer of polar lifts by transposition. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 290000
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [PolynormableSpace ℂ Y]
    (T : Y →ₗ[ℂ] StrongDual ℂ X) (S : X →ₗ[ℂ] StrongDual ℂ Y)
    (ev : ∀ x y, T y x = S x y)

include ev in
theorem bounded_polar_preimage (ht : LiftsPolars T)
    (q : Seminorm ℂ Y) (c : Continuous q) :
    IsVonNBounded ℂ (S ⁻¹' unitPolar q c) := by
  apply (PolynormableSpace.withSeminorms ℂ X).isVonNBounded_iff_seminorm_bounded.mpr
  rintro ⟨p,h⟩
  obtain ⟨D,b,d⟩ := ht p h
  obtain ⟨r,u,w⟩ := (PolynormableSpace.withSeminorms ℂ Y).isVonNBounded_iff_seminorm_bounded.mp
    b ⟨q,c⟩
  refine ⟨r,u,fun x hx => ?_⟩
  obtain ⟨f,hf,e⟩ := unitPolar_witness p h x
  obtain ⟨y,hy,rfl⟩ := d hf
  change p x < r
  rw [← e,ev]
  exact (unitPolar_le (show S x ∈ unitPolar q c from hx) y).trans_lt (w y hy)

include ev in
theorem transpose_lifts (ht : LiftsPolars T) (s : Surjective S) : LiftsPolars S := by
  intro q c
  exact ⟨_,bounded_polar_preimage T S ev ht q c,
    fun f hf => by
      obtain ⟨x,rfl⟩ := s f
      exact ⟨x,hf,rfl⟩⟩

end ANNS.ChapterIII.SupportDuality
