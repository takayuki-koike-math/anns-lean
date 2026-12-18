module

public import Oka.SectionRingFunctor
public import Oka.AnalyticSpaceUnitDominant
public import Oka.IdealSteinCorrespondence

/-! Kernels of pullback, proper images over Stein bases, and the detection of epimorphisms on global sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SectionRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticSpace SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {d n : ℕ}

abbrev kernel (f : X ⟶ Y) : Ideal (Obj Y) := RingHom.ker (map f).toRingHom

theorem kernel_eq (f : X ⟶ Y) :
    kernel f = IdealFamily.sections (ProperImage.equations f) := by
  ext s
  rw [IdealFamily.mem_sections]
  constructor
  · intro t y
    exact ProperImage.annihilates f (show y ∈ (⊤ : Opens Y) from trivial) s t
  intro l
  change Transfer.pull f.lift.σ ⊤ s = 0
  apply GermFamily.germ_ext
  intro x
  rw [map_zero]
  exact (pullAt_global f.lift x.val s).symm.trans
    (ProperImage.to_kernel f x.val (l (f.base x.val)))

theorem image_ideal (H : IsStein Y.A) (f : X ⟶ Y) (h : IsProperMap f.base) :
    AnalyticSets.ext (kernel f) = ProperImage.equations f := by
  rw [kernel_eq]
  exact (ProperImage.ideal f h).finite.extend Y.T Y.scalars H Y.coherent

theorem epi_iff (H : IsStein Y.A) (f : X ⟶ Y) (h : IsProperMap f.base) :
    Epi f ↔ Function.Injective (map f) := by
  constructor
  · intro a
    exact (UnitMap.epi_iff_sections f h).mp a ⊤
  intro k
  apply (UnitMap.epi_iff_ideal f h).mpr
  intro y
  have t : kernel f = ⊥ := RingHom.injective_iff_ker_eq_bot _ |>.mp k
  rw [← image_ideal H f h,t]
  exact Ideal.map_bot
end Oka.Grauert.AnalyticSpace.SectionRing
