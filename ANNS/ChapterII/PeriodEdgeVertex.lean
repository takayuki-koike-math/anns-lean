module

public import ANNS.ChapterII.PeriodEdgeAgreement
public import ANNS.ChapterII.SingularEdgeSpaces

/-! # ANNS II.3.81–84. Evaluation of the constant-sheaf frame on arbitrary open intersections. -/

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


theorem point_value (W : Opens M) (f : (locallyConstant M ℂ).group W) (x : W) :
    (((iso E).hom.hom.app (op W) f : sectionGroup c₀ hc₀ A₀ W)).val.val x.val
      (fun i : Fin 0 ↦ i.elim0) 0 = f.val x := by
  obtain ⟨V,hx,i,h⟩ := local_scalar ((constantSections W).symm f) x
  let g := (GX M ℂ).obj.map (homOfLE i).op f
  let a : sectionGroup c₀ hc₀ A₀ W := (iso E).hom.hom.app (op W) f
  have he : BundleConnection.Primal.Open.restriction A₀ V W i a.val =
      constantForm c₀ hc₀ A₀ ht₀ V (fun _ ↦ f.val x) := by
    have hn : OrderedCech.Parallel.restriction c₀ hc₀ A₀ i a =
        ((iso E).hom.hom.app (op V) g : sectionGroup c₀ hc₀ A₀ V) :=
      (ConcreteCategory.congr_hom ((iso E).hom.hom.naturality (homOfLE i).op) f).symm
    exact (congrArg Subtype.val hn).trans (constant_value c₀ hc₀ A₀ ht₀ V g _ h)
  have hi := BundleConnection.Primal.Open.restriction_apply A₀ V W i a.val hx
  rw [he] at hi
  change (show Fin 1 → ℂ from a.val.val x.val (fun i : Fin 0 ↦ i.elim0)) 0 = _
  rw [← hi, constantForm_apply _ _ _ _ _ _ hx]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem simplex_vertex (W : Opens M) (s : (subsetSimplicial E M (W : Set M)) _⦋0⦌) :
    (simplexOfSubset s).val SimplexCurrents.zeroPoint =
      TopCat.toSSetObj₀Equiv (X := M) s.val.val := by
  rw [← ordinary_simplexOfSubset s]
  apply congrArg (simplexOfSubset s).val
  exact Subtype.ext (funext fun i : Fin 0 ↦ i.elim0)

def fromSections (m : ℕ) (a : OrderedCech.Comparison.A (GX M ℂ) U m)
    (ha : d (GX M ℂ) U m a = 0) : Z c₀ hc₀ A₀ U m := by
  let z := (bundleCochains c₀ hc₀ A₀ U m).symm (cm U (iso E).hom m a)
  refine ⟨z,?_⟩
  apply (bundleCochains c₀ hc₀ A₀ U (m+1)).injective
  change bundleCochains c₀ hc₀ A₀ U (m+1)
    (NativeCechFlat.parallelCoboundary c₀ hc₀ A₀ U m z) = _
  rw [bundleCochains_d, map_zero]
  unfold z
  rw [AddEquiv.apply_symm_apply,d_cm,ha,map_zero]

theorem fromSections_class (m : ℕ) (a : OrderedCech.Comparison.A (GX M ℂ) U m)
    (ha : d (GX M ℂ) U m a = 0) :
    hm U (iso E).hom m (cl a ha) = classes c₀ hc₀ A₀ U m (fromSections U E m a ha) := by
  rw [cl_cm]
  rfl

end ANNS.ChapterII.CechPeriod
