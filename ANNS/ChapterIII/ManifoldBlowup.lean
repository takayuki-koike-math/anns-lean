module

public import ANNS.ChapterIII.BlowupDense
public import ANNS.ChapterIII.NativeBlowupTangent
public import ANNS.ChapterIII.ManifoldMaps

/-! # ANNS III.2.15. Point blow-up of a complex manifold, in the category over ℂ. -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open LocRingSpC Atlas

variable {R S : LocRingSpC} {x y : R.space}

namespace PointBlowup

namespace Center

variable {A : Atlas X} {p : X} (c : Center A p n) [T2Space X] [SecondCountableTopology X]

theorem remark_2_15 :
    IsComplexManifold c.atlas.object ∧ IsProperMap c.proj ∧ Function.Surjective c.proj ∧
      c.atlas.Regular A c.proj ∧ IsSubmanifold c.atlas c.divisor ∧
      ∀ z, ¬ c.atlas.LocallyBiholomorphicAt A c.proj z ↔ c.proj z = p ∧ 1 ≤ n := by
  refine ⟨c.manifold,c.proper,c.onto,c.regular,c.hypersurface,fun z ↦ ?_⟩
  rw [c.local_iff,not_or,not_not,Nat.one_le_iff_ne_zero]

end Center

variable (h : IsComplexManifold R) (hp : h.chart.dimension x = n+1)

/-- The only dimension hypothesis is at the center. -/
def origin (hp : h.chart.dimension x = n+1) : Center h.chart.atlas x n := Center.choose hp

def blowup (hp : h.chart.dimension x = n+1) : LocRingSpC :=
  let := h.hausdorff
  (origin h hp).atlas.object

def blowdown (hp : h.chart.dimension x = n+1) : blowup h hp ⟶ R :=
  let := h.hausdorff
  (origin h hp).morphism ≫ h.chart.identification.hom

theorem manifold :
    IsComplexManifold (blowup h hp) ∧ IsProperMap (blowdown h hp).val.base ∧
    Function.Surjective (blowdown h hp).val.base := by
  let := h.hausdorff
  let := h.countable
  exact ⟨(origin h hp).manifold,(origin h hp).proper,(origin h hp).onto⟩

theorem independent : letI := h.hausdorff
    ∀ {m : ℕ} (b : Center h.chart.atlas x m),
      ∃ i : blowup h hp ≅ b.atlas.object,
        i.hom ≫ b.morphism ≫ h.chart.identification.hom = blowdown h hp := by
  let := h.hausdorff
  intro m b
  obtain ⟨i,hi⟩ := (origin h hp).all_coordinates b
  exact ⟨i,by rw [← Category.assoc,hi]; rfl⟩

theorem curve (h₁ : h.chart.dimension x = 0+1) :
    ∃ i : blowup h h₁ ≅ R, i.hom = blowdown h h₁ := by
  let := h.hausdorff
  exact ⟨(origin h h₁).curveIso.toIso ≪≫ h.chart.identification,rfl⟩

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
