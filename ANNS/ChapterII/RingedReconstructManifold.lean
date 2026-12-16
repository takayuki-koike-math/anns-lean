module

public import ANNS.ChapterII.RingedReconstructLocal
public import ANNS.ChapterII.RingedReconstructOpen

/-! # II.3.97. Characterization of smooth manifolds as complex locally ringed spaces -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


open scoped Manifold ContDiff
open Topology Filter

namespace LocRingSpC
open LocallyRingedSpace.IsOpenImmersion
variable {X Y : LocRingSpC}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


theorem LocallyEuclidean.ofIso (h : X.LocallyEuclidean E) (e : X ≅ Y) :
    Y.LocallyEuclidean E := by
  apply locallyEuclidean_of_patches
  intro y
  let p := e.inv.val.base y
  let a := h.patches p
  refine ⟨a.V,a.i ≫ e.hom,?_,a.center,?_⟩
  · change LocallyRingedSpace.IsOpenImmersion (a.i.val ≫ (forget.mapIso e).hom)
    infer_instance
  · exact (congrArg e.hom.val.base a.atCenter).trans
      (congrArg (fun k : Y ⟶ Y ↦ k.val.base y) e.inv_hom_id)

namespace SmoothChart

variable {Z : TopCat.{0}} [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]

def patch (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : TopCat.{0}) [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z] (p : Z) :
    Patch (Functions.smooth 𝓘(ℝ,E) Z).object E p := by
  let e := chartAt E p
  let V : Opens E := ⟨e.target,e.open_target⟩
  let g : V → Z := fun y ↦ e.symm y.val
  have ha : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ Z :=
    IsManifold.chart_mem_maximalAtlas p
  have hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ g := fun y ↦
    (contMDiffAt_subtype_iff (x := y)).mpr
      (contMDiffAt_symm_of_mem_maximalAtlas ha y.property)
  let i : euclid V ⟶ (Functions.smooth 𝓘(ℝ,E) Z).object :=
    Functions.smoothMap (X := TopCat.of V) (Y := Z) hg
  have hh : LocallyRingedSpace.IsOpenImmersion i.val :=
    immersion i e.symm.isOpenEmbedding_restrict e (fun y ↦ e.right_inv y.property)
      (fun y ↦ contMDiffAt_of_mem_maximalAtlas ha (e.map_target y.property))
  exact ⟨V,i,hh,⟨e p,e.map_source (mem_chart_source E p)⟩,e.left_inv (mem_chart_source E p)⟩

theorem smooth_locallyEuclidean :
    (Functions.smooth 𝓘(ℝ,E) Z).object.LocallyEuclidean E :=
  locallyEuclidean_of_patches (patch E Z)

end SmoothChart

/-- The local models determine a smooth structure and the initial sheaf, over
the identity on the entire underlying space. Hausdorffness and second countability
can be imposed unchanged on either side. -/
theorem example_3_97_characterization [FiniteDimensional ℝ E] :
    X.LocallyEuclidean E ↔ ∃ _ : ChartedSpace E X.space, IsManifold 𝓘(ℝ,E) ∞ X.space ∧
      ∃ e : (Functions.smooth 𝓘(ℝ,E) X.space.toTopCat).object ≅ X,
        e.hom.val.base = 𝟙 X.space.toTopCat := by
  refine ⟨example_3_97_reconstruction,?_⟩
  rintro ⟨a,h,e,_⟩
  exact SmoothChart.smooth_locallyEuclidean.ofIso e

end LocRingSpC
end ANNS.ChapterII.Ringed
