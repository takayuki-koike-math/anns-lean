module

public import ANNS.ChapterIII.RiemannSurfaces
public import ANNS.ChapterIII.PureByBranches

/-! # ANNS III.2.50. Curves and surfaces without imposing smoothness or reducedness -/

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

def ComplexCurve (R : LocRingSpC) : Prop := IsComplexSpace R ∧ Dimension.Pure R 1

def ComplexSurface (R : LocRingSpC) : Prop := IsComplexSpace R ∧ Dimension.Pure R 2

theorem nonsingular_curve :
    ComplexCurve R ∧ NonSingular R ↔ Nonempty R.space ∧ IsComplexCurve R := by
  constructor
  · rintro ⟨⟨h,hd⟩,hs⟩
    have hm := (manifold_iff_nonSingular h).mpr hs
    exact ⟨hd.1,hm,((Dimension.remark_2_41 hm).mp hd).2⟩
  rintro ⟨hn,h,hd⟩
  exact ⟨⟨example_2_31_i h,(Dimension.remark_2_41 h).mpr ⟨hn,hd⟩⟩,h.chart⟩

theorem nonsingular_surface :
    ComplexSurface R ∧ NonSingular R ↔ Nonempty R.space ∧ IsComplexSurface R := by
  constructor
  · rintro ⟨⟨h,hd⟩,hs⟩
    have hm := (manifold_iff_nonSingular h).mpr hs
    exact ⟨hd.1,hm,((Dimension.remark_2_41 hm).mp hd).2⟩
  rintro ⟨hn,h,hd⟩
  exact ⟨⟨example_2_31_i h,(Dimension.remark_2_41 h).mpr ⟨hn,hd⟩⟩,h.chart⟩

theorem remark_2_50 :
    ComplexCurve R ∧ NonSingular R ∧ ConnectedSpace R.space ↔ IsRiemannSurface R := by
  rw [← and_assoc,nonsingular_curve]
  exact ⟨fun h ↦ ⟨h.1.2,h.2⟩,fun h ↦ ⟨⟨h.2.toNonempty,h.1⟩,h.2⟩⟩

theorem ComplexCurve.not_surface (h : ComplexCurve R) : ¬ ComplexSurface R :=
  fun g ↦ (by decide : (1 : ℕ) ≠ 2) (h.2.unique g.2)

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
