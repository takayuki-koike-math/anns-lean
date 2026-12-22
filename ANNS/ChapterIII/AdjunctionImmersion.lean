module

public import ANNS.ChapterIII.AdjunctionJets
public import ANNS.ChapterIII.KodairaRatios
public import ANNS.ChapterIII.IntersectionRegularMap

/-! # ANNS III.2.145 and Exercise III.3(i). A surjection of analytic stalks gives an immersion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

open Atlas KodairaEmbedding
open QuotientCoherence (germAt)
open IsLocalRing
variable {x : X} {U : Opens X}

open Cartier.Pullback Cartier.Puncture
variable (f : B.object ⟶ A.object) {y : Y}

theorem zero_from_ambient (v : H (B.chart y).dim)
    (hv : (B.chart y).deriv (A.chart (f.val.base y)) (Functions.base f) y v = 0)
    (z : LocalRing A.object (f.val.base y)) :
    (tangentJet (tangentCurve B y v) (sharp f y z)).snd = 0 := by
  obtain ⟨D,hd,t,rfl⟩ := A.object.space.presheaf.exists_germ_eq z
  let r : A.Ring D := t
  let V := Functions.pre (Functions.base f) D
  let s : B.Ring V := f.val.c.app (op D) t
  let c := tangentCurve B y v
  have hy : y ∈ V := hd
  have he : Atlas.extend s ∘ c.fn =ᶠ[𝓝 (0:ℂ)] (Atlas.extend r ∘ Functions.base f) ∘ c.fn := by
    filter_upwards [c.near hy] with w hw
    exact (Atlas.extend_eq s ⟨_,hw⟩).trans ((Atlas.pullback f D r ⟨_,hw⟩).trans
      (Atlas.extend_eq r ⟨_,hw⟩).symm)
  have hu := vanishing_along (Atlas.regular_of_morphism f y) v hv (Atlas.extend_good r hd)
  change (tangentJet c (sharp f y (germAt A.object hd t))).snd = 0
  rw [sharp_germ,tangent_germ c hy s]
  exact he.deriv_eq.trans hu.deriv

theorem immersion_stalk (h : Surjective (sharp f y)) :
    B.ImmersionAt A (Functions.base f) y := by
  refine ⟨Atlas.regular_of_morphism f y,?_⟩
  intro u v he
  apply sub_eq_zero.mp
  apply tangent_zero (A:=B) (x:=y)
  intro t ht
  apply RingHom.mem_ker.mpr
  apply TrivSqZeroExt.ext
  · exact (tangent_first _ _).trans ((B.object.germValue_eq_zero y t).mpr ht)
  obtain ⟨z,rfl⟩ := h t
  exact zero_from_ambient f (u-v) (by rw [map_sub];exact sub_eq_zero.mpr he) z

theorem immersion_of_stalks (h : ∀ y,Surjective (sharp f y)) :
    B.Immersion A (Functions.base f) := fun y => immersion_stalk f (h y)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction