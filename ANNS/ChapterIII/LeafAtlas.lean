module

public import ANNS.ChapterIII.IntegralLeaf
public import ANNS.ChapterIII.EmbeddedImage

/-! # ANNS III.2.10(iii). Natural complex structure and holomorphic immersion of each leaf -/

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

namespace LeviLeaf

open Function Complex Hypersurface OneOne Defining

variable {L E : Type} [TopologicalSpace L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Atlas X} {ι : L → X} {u : E} {p q : L}

variable [ChartedSpace E L] [FiniteDimensional ℝ E] {M : Set X}

namespace Integral

variable (h : Integral E A M ι (m+1))

def complexAtlas : Atlas L where
  chart p := (h.frame p).inner
  mem p := h.here p
  transition p q := (h.frame p).transition (h.frame q) h.continuous

theorem pure_leaf : h.complexAtlas.Pure m := fun _ ↦ rfl

theorem admits (c : LeafChart A ι (m+1) m) : h.complexAtlas.Admits c.inner :=
  fun p hp ↦ ⟨(h.frame p).transition c h.continuous (h.here p) hp,
    c.transition (h.frame p) h.continuous hp (h.here p)⟩

theorem regular : h.complexAtlas.Regular A ι := by
  intro p
  let a := h.frame p
  exact (Atlas.coordinates (h.admits a) a.admitted (h.here p) (a.into (h.here p))).mpr
    (a.inclusion h.continuous (h.here p))

theorem immersion : h.complexAtlas.Immersion A ι := by
  intro p
  let a := h.frame p
  exact (Atlas.immersionAt_iff (h.regular p) (h.admits a) a.admitted (h.here p)
    (a.into (h.here p))).mpr (a.injective (h.here p))

theorem natural {B : Atlas L} (hb : B.Immersion A ι) :
    h.complexAtlas.Equivalent B :=
  ⟨fun p ↦ (hb p).lift (g := id) continuousAt_id (h.regular p),
    fun p ↦ (h.immersion p).lift (g := id) continuousAt_id (hb p).1⟩

theorem mini_exercise_2_10_iii [T2Space L] [SecondCountableTopology L] :
    IsComplexManifold h.complexAtlas.object ∧ h.complexAtlas.Pure m ∧
      h.complexAtlas.Immersion A ι ∧
      (∀ a : LeafChart A ι (m+1) m, h.complexAtlas.Admits a.inner) ∧
      ∀ B : Atlas L, B.Immersion A ι → h.complexAtlas.Equivalent B :=
  ⟨h.complexAtlas.manifold,h.pure_leaf,h.immersion,h.admits,fun _ ↦ h.natural⟩

end Integral

end LeviLeaf


end ANNS.ChapterIII.ComplexGeometry
