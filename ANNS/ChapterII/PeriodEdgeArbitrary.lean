module

public import ANNS.ChapterII.PeriodEdgeSections

/-! # ANNS II.3.81–84. Compatibility of both edges on an arbitrary open cover. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.CechPeriod

open scoped ContDiff Manifold Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open OrderedCech.TopologicalComparison OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {M : TopCat.{0}} {ι : Type} (U : ι → Opens M)

open SmoothSingular
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

open Bundle NativeIdentityFlat NativeIdentityCanonical
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

open LocalDeRham LocalDeRham.ScalarDescent
open OrderedCech.Parallel
attribute [local instance] ANNS.ChapterII.sections_additive
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1

variable (hu : iSup U = ⊤)

/-- The two horizontal edge inclusions agree on the level of total cycles. -/
theorem sections_ordinary (m : ℕ) (a : SecC U m) (ha : d (GX M ℂ) U m a = 0)
    (b : ordinary (M := M) m) (hb : singularClass m b = SingularEdge.toSingular hu ℂ m (cl a ha)) :
    ∃ w : TC (smooth U E) m, (periodHom U E D).ambient
      (NativeCechFlat.parallelTotalCycle c₀ hc₀ A₀ U m (fromSections U E m a ha)).val = w.val ∧
      unionTotalEquiv (smooth U E) ℂ m
          (scClass _ m (pull (union (smooth U E)).ι m (pull (subcomplex E M).ι m b))) =
        cls (smooth U E) m w := by
  have e : unionTotalEquiv (patches U) ℂ m (scClass _ m (pull (union (patches U)).ι m b)) =
      SingularEdge.entry a ha := by
    rw [union_class]
    have he := SingularEdge.toTotal_class hu (G := ℂ) (m := m) b
    have hh : SingularEdge.ordinaryClass M ℂ m b = SingularEdge.toSingular hu ℂ m (cl a ha) := hb
    rw [hh,SingularEdge.toTotal_toSingular,SingularEdge.fromCover_cl] at he
    exact he.symm
  let g := restrictionHom (patches U) (subcomplex E M).ι
  let y := SingularEdge.cycle a ha
  rw [← restriction_total,e]
  refine ⟨⟨g.ambient y.val,g.ambient_total _ _ y.property.1,?_⟩,
    section_ambient U E D m a ha,rfl⟩
  change (signedDiagram (smooth U E) ℂ).d (g.ambient y.val) = 0
  rw [g.ambient_d,show (signedDiagram (patches U) ℂ).d y.val = 0 from y.property.2,map_zero]

abbrev viaKappa (m : ℕ) (z : OrderedCech.Comparison.Hc (GX M ℂ) U m) :=
  (constantCohomology M m).symm (kappa (GX M ℂ) m hu z)

theorem sections_total (m : ℕ) (a : SecC U m) (ha : d (GX M ℂ) U m a = 0) :
    NativeCechFlat.globalGeneralTotalEquiv c₀ hc₀ A₀ U m
      ((Primitive.toGlobal E U D hu m).symm (deRham E D m (viaKappa U hu m (cl a ha)))) =
      Descent.totalClass c₀ hc₀ A₀ U m (NativeCechFlat.parallelTotalCycle c₀ hc₀ A₀ U m
        (fromSections U E m a ha)) := by
  have h := Descent.parallel_edge c₀ hc₀ A₀ U hu m (fromSections U E m a ha)
  rw [← fromSections_class, kappa_natural, frame_formula,global_translation E U D hu] at h
  exact h

end ANNS.ChapterII.CechPeriod
