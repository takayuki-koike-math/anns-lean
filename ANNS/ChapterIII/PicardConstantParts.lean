module

public import ANNS.ChapterIII.UedaRealAction

/-! # ANNS III.2.138. Real and imaginary parts in the cohomology of the constant sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
attribute [local instance] OrderedCech.has_ext realModule
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
variable {X : TopCat.{0}}


abbrev i₀ := Complex.ofRealHom.toAddMonoidHom
abbrev i₁ : ℝ →+ ℂ where
  toFun r := r * Complex.I
  map_add' a b := by rw [Complex.ofReal_add,add_mul]
  map_zero' := by simp
abbrev p₀ : ℂ →+ ℝ where
  toFun z := z.re
  map_add' _ _ := rfl
  map_zero' := rfl
abbrev p₁ : ℂ →+ ℝ where
  toFun z := z.im
  map_add' _ _ := rfl
  map_zero' := rfl

theorem comp_class {K L : Type} [AddCommGroup K] [AddCommGroup L] (f : K →+ L)
    (g : L →+ K) (h : ∀ x,g (f x) = x) (a : Class X K) :
    onClass X g (onClass X f a) = a := by
  have he : change X f ≫ change X g = 𝟙 (GX X K) := by
    ext U s
    apply Subtype.ext
    funext x
    exact h (s.val x)
  unfold onClass
  rw [← Sheaf.H.map_comp_apply,he,Sheaf.H.map_id_apply]

theorem zero_class {K L : Type} [AddCommGroup K] [AddCommGroup L] (f : K →+ L)
    (g : L →+ K) (h : ∀ x,g (f x) = 0) (a : Class X K) :
    onClass X g (onClass X f a) = 0 := by
  have he : change X f ≫ change X g = 0 := by
    ext U s
    apply Subtype.ext
    funext x
    exact h (s.val x)
  unfold onClass
  rw [← Sheaf.H.map_comp_apply,he]
  have hz := Sheaf.H.map_add_apply (0 : GX X K ⟶ GX X K) 0 a
  rw [zero_add] at hz
  exact add_eq_left.mp hz.symm

theorem class_re_im (a : Class X ℂ) :
    onClass X i₀ (onClass X p₀ a) + onClass X i₁ (onClass X p₁ a) = a := by
  have he : (change X p₀ ≫ change X i₀) + (change X p₁ ≫ change X i₁) = 𝟙 (GX X ℂ) := by
    ext U s
    apply Subtype.ext
    funext x
    exact Complex.re_add_im (s.val x)
  unfold onClass
  rw [← Sheaf.H.map_comp_apply,← Sheaf.H.map_comp_apply,
    ← Sheaf.H.map_add_apply,he,Sheaf.H.map_id_apply]

def parts (X : TopCat.{0}) : Class X ℂ ≃+ Class X ℝ × Class X ℝ where
  toFun a := (onClass X p₀ a,onClass X p₁ a)
  invFun z := onClass X i₀ z.1 + onClass X i₁ z.2
  left_inv a := class_re_im a
  right_inv z := by
    dsimp only
    rw [map_add (onClass X p₀),map_add (onClass X p₁),comp_class i₀ p₀ (fun _ => rfl),zero_class i₁ p₀
      (fun r => by change ((r:ℂ) * Complex.I).re = 0; simp),
      comp_class i₁ p₁ (fun r => by change ((r:ℂ) * Complex.I).im = r; simp),
      zero_class i₀ p₁ (fun _ => rfl),add_zero,zero_add]
  map_add' x y := Prod.ext (map_add (onClass X p₀) x y) (map_add (onClass X p₁) x y)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
