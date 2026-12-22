module

public import ANNSUedaBridge.AffineStein
public import ANNS.ChapterIII.UedaRealAction
public import ANNS.ChapterIII.UnitaryLineCriterion

/-! # ANNS V.4.10. Torsion in the integral Chern class gives zero real class. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open ANNS.ChapterII HolBundle HolBundle.Presentation
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open CategoryTheory
open HolBundle.Presentation.Dolbeault.ScalarForms.Smooth
open HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.Flatness
attribute [local instance] OrderedCech.has_ext
namespace LinearPart

open UedaEstimate.Cech
variable {S : TopCat.{0}}

/-- The degree-one coefficient action from III.2.174, in arbitrary degree. -/
def act (a : Hs (GX S ℝ) n) : ℝ →+ Hs (GX S ℝ) n where
  toFun r := Sheaf.H.map (change S (scale r)) n a
  map_add' r t := by rw [scale_add,Sheaf.H.map_add_apply]
  map_zero' := by
    have h := Sheaf.H.map_add_apply (change S (scale 0)) (change S (scale 0)) (n := n) a
    rw [← scale_add,zero_add] at h
    exact add_left_cancel ((add_zero _).trans h).symm

theorem real_free {a : Hs (GX S ℝ) n} {m : ℕ} (hm : 0 < m) (he : m • a = 0) :
    a = 0 := by
  have h₁ : act a 1 = a := by
    change Sheaf.H.map (change S (scale 1)) n a = a
    rw [scale_one,Sheaf.H.map_id_apply]
  have h₂ : act a (m : ℝ) = 0 := by
    rw [← nsmul_one,map_nsmul,h₁,he]
  have hx : (m : ℝ) ≠ 0 := by positivity
  have h : act a ((m : ℝ)⁻¹ * m) = 0 := by
    change Sheaf.H.map (change S (scale ((m : ℝ)⁻¹ * m))) n a = 0
    rw [scale_mul,Sheaf.H.map_comp_apply]
    exact (congrArg (Sheaf.H.map (change S (scale (m : ℝ)⁻¹)) n) h₂).trans (map_zero _)
  rwa [inv_mul_cancel₀ hx,h₁] at h

variable [T2Space X] [CompactSpace X]

def Torsion (L : HolBundle.Object A 1) := IsOfFinAddOrder (c1 (X := TopCat.of X) L.data)

theorem Torsion.vanish {L : HolBundle.Object A 1} (h : Torsion L) :
    realC1 (X := TopCat.of X) L.data = 0 := by
  apply real_free (addOrderOf_pos_iff.mpr (show IsOfFinAddOrder (c1 (X := TopCat.of X) L.data) from h))
  rw [realC1,← map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]

end LinearPart

end
end ANNS.ChapterV.Affine
