module

public import ANNS.ChapterII.FlatChernSmooth
public import ANNS.ChapterII.FlatChernNatural

/-! # ANNS II.3.86–88. Smooth pullback of the given atlas and the naturality of the forgetful square. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.ContinuousAtlas

open ANNS.AlgebraicTopology CousinData
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped ContDiff Manifold
attribute [local instance] OrderedCech.has_ext
namespace Smooth
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {X : TopCat.{0}}
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] {Y : TopCat.{0}}
    [ChartedSpace B Y] [IsManifold 𝓘(ℝ,B) ∞ Y] (f : Y ⟶ X)
    (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ f)


omit [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,B) ∞ Y] in
include hf in
theorem pull_transitions {ι : Type} {c : Cocycle ι X ℂˣ} (h : SmoothTransitions E c) :
    SmoothTransitions B (c.pullback f.hom) := by
  intro i j x
  let g : X → ℂ := fun t ↦ (c.transition i j t).val
  let z : ↥(opens c i ⊓ opens c j) := ⟨f x.val,x.property⟩
  have hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ g (f x.val) :=
    (contMDiffAt_subtype_iff (x := z)).mp (h i j z)
  exact (hg.comp x.val (hf x.val)).comp x contMDiff_subtypeVal.contMDiffAt

def pullSmooth (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ f) (P : Presented E X) : Presented B Y :=
  ⟨pullBundle f P.val,pull_transitions E B f hf P.property⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] [T2Space X] [T2Space Y]
    [SigmaCompactSpace X] [SigmaCompactSpace Y]

/-- Pull back the underlying topological bundle and use the unique smooth
isomorphism class on it. For smooth maps this is the actual pulled-back
smooth atlas by `pullClasses_apply`. -/
def pullClasses : Classes E X →+ Classes B Y :=
  (forgetAddEquiv B Y).symm.toAddMonoidHom.comp
    ((pullLines f).comp (forgetAddEquiv E X).toAddMonoidHom)

theorem pullClasses_forget (L : Classes E X) :
    forgetAddEquiv B Y (pullClasses E B f L) = pullLines f (forgetAddEquiv E X L) :=
  (forgetAddEquiv B Y).apply_symm_apply _

theorem pullClasses_apply (P : Presented E X) :
    pullClasses E B f (smoothBundleClass P) = smoothBundleClass (pullSmooth E B f hf P) := by
  apply (forgetAddEquiv B Y).injective
  rw [pullClasses_forget,forgetAddEquiv_apply,forgetAddEquiv_apply,pullLines_apply]
  rfl

theorem smoothChern_pull (L : Classes E X) :
    BaseMap.pullConstant f ℤ 2 (smoothChern E X L) = smoothChern B Y (pullClasses E B f L) := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace B Y
  rw [← smoothChern_forget,← smoothChern_forget,pullClasses_forget,pull_class]

theorem example_3_87_pull (L : Classes E X) :
    example_3_87_singular B Y (pullClasses E B f L) =
      singularPullback ℤ f.hom 2 (example_3_87_singular E X L) := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace B Y
  rw [← singular_forget,← singular_forget,pullClasses_forget,singularClass_pull]

theorem pullClasses_homotopic {g : Y ⟶ X} (h : TopCat.Homotopy f g) (L : Classes E X) :
    pullClasses E B f L = pullClasses E B g L := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace B Y
  apply (forgetAddEquiv B Y).injective
  rw [pullClasses_forget,pullClasses_forget,pullLines_homotopic (SingularEdge.lc_of_charted B Y) h]

end Smooth

end ANNS.ChapterII.ContinuousAtlas
