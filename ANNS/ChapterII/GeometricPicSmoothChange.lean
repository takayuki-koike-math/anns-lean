module

public import ANNS.ChapterII.GeometricPicCoefficients
public import ANNS.ChapterII.FlatChernSmoothPull

/-! # ANNS II.3.104. Smooth pullback and the natural comparison of the Chern maps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricPic

open Descent Modules
open InternalHom (space)
open GeometricDescent (atPoint smoothRing)
open OrderedCech OrderedCech.Comparison
open Transition (UnitGroup)
open scoped Manifold ContDiff Classical
attribute [local instance] has_ext
variable {S : TopCat.{0}} {B : Functions S} {U V : Opens S} {P : AddLocal S UnitGroup}

open FramePullback (onUnits picMap)
open ContinuousAtlas
open OrderedCech.TopologicalComparison
variable {T : TopCat.{0}}
namespace Smooth
open ContinuousAtlas.Smooth
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E S]
    (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H T]
    (f : T ⟶ S) (hf : ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ f)

def morphism (hf : ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ f) : CM H T ⟶ CM E S :=
  induce (B := smoothRing E S) (C := smoothRing H T) f
    (fun _ x h ↦ ContMDiffAt.comp x h (hf x))

theorem inclusion_morphism :
    inclusion H T ≫ morphism E H f hf = Continuous.morphism f ≫ inclusion E S := by
  rfl

variable [IsManifold 𝓘(ℝ,E) ∞ S] [IsManifold 𝓘(ℝ,H) ∞ T]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] [T2Space S] [T2Space T]
    [SigmaCompactSpace S] [SigmaCompactSpace T]

theorem toContinuous_natural (p : Pic (CM E S)) :
    toContinuous H T (picMap (morphism E H f hf) p) =
      picMap (Continuous.morphism f) (toContinuous E S p) := by
  rw [toContinuous_eq,toContinuous_eq,← FramePullback.picMap_comp,← FramePullback.picMap_comp,
    inclusion_morphism]

theorem lines_natural (p : Pic (CM E S)) :
    smoothLines H T (picMap (morphism E H f hf) p) = pullClasses E H f (smoothLines E S p) := by
  have h := congrArg (Continuous.continuousLines T) (toContinuous_natural E H f hf p)
  simp only [Continuous.lines_natural,toContinuous,AddEquiv.trans_apply,AddEquiv.apply_symm_apply] at h
  apply (forgetAddEquiv H T).injective
  rw [pullClasses_forget]
  exact h

theorem picMap_atlas (b : Presented E S) :
    picMap (morphism E H f hf) (ofData (atlas b)) = ofData (atlas (pullSmooth E H f hf b)) := by
  apply (smoothLines H T).injective
  rw [lines_natural,smoothLines_atlas,smoothLines_atlas,pullClasses_apply E H f hf]

theorem chern_natural (p : Pic (CM E S)) :
    chern H T (picMap (morphism E H f hf) p) = BaseMap.pullConstant f ℤ 2 (chern E S p) := by
  rw [chern_lines,chern_lines,lines_natural,smoothChern_pull E H f]

theorem homotopy {g : T ⟶ S} (hg : ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ g)
    (h : TopCat.Homotopy f g) (p : Pic (CM E S)) :
    picMap (morphism E H f hf) p = picMap (morphism E H g hg) p := by
  apply (smoothLines H T).injective
  rw [lines_natural,lines_natural,pullClasses_homotopic E H f h]

end Smooth

end ANNS.ChapterII.Ringed.GeometricPic
