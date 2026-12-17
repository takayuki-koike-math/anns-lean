import ANNS.ChapterIII.PointBlowups

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open scoped Manifold ContDiff Topology Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {n m : ℕ}

open CategoryTheory ANNS.ChapterII ANNS.ChapterII.Ringed
open PointBlowup

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

example {R : LocRingSpC} (h : IsComplexManifold R) {x : R.space}
    (hp : h.chart.dimension x = n+1) :
    IsComplexManifold (blowup h hp) ∧ IsProperMap (blowdown h hp).val.base ∧
      Function.Surjective (blowdown h hp).val.base :=
  PointBlowup.manifold h hp

example {R : LocRingSpC} (h : IsComplexManifold R) {x : R.space}
    (hp : h.chart.dimension x = 1) : ∃ i : blowup h (n := 0) hp ≅ R,
      i.hom = blowdown h (n := 0) hp :=
  PointBlowup.curve h hp

variable [T2Space X] {x : X} (c d : Center A x n)

example : (c.compare d).toIso.hom ≫ d.morphism = c.morphism := c.over_ringed d

example (z : c.divisor) : c.hypersurface.atlas.dim z = n ∧ c.hypersurface.codim z = 1 :=
  ⟨(c.dimensions z).1,(c.dimensions z).2.1⟩

example (h : A.Pure (n+1)) : letI := h.charted
    (Center.tangentAtlas h x).Biholo c.hypersurface.atlas := c.nativeIso h

example (hn : 0 < n) (z : c.divisor) :
    ¬ c.atlas.LocallyBiholomorphicAt A c.proj z.val := by
  rw [c.local_iff]
  exact not_or.mpr ⟨fun h ↦ h z.property,Nat.ne_of_gt hn⟩
