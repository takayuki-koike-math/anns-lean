module

public import ANNS.ChapterII.TopologicalComparison
public import ANNS.ChapterII.TransitionCoefficients
public import ANNS.ChapterII.TransitionTriangulated

/-! # Mini-Exercise II.3.88. The locally constant exponential sequence of sheaves -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
variable {X : TopCat.{0}}

theorem exact_of_sections (T : ShortComplex (AbSheaf X))
    (hi : ∀ U, Function.Injective (T.f.hom.app U))
    (he : ∀ U (y : T.X₂.obj.obj U), T.g.hom.app U y = 0 →
      ∃ x, T.f.hom.app U x = y) : T.Exact ∧ Mono T.f := by
  have hm : Mono T.f := by
    constructor
    intro F a b h
    ext U x
    exact hi U (ConcreteCategory.congr_hom
      (congrArg (fun f : F ⟶ T.X₂ ↦ f.hom.app U) h) x)
  have lift {F : AbSheaf X} (a : F ⟶ T.X₂) (ha : a ≫ T.g = 0) :
      ∃ b : F ⟶ T.X₁, b ≫ T.f = a := by
    choose l hl using fun U (x : F.obj.obj U) ↦ he U (a.hom.app U x)
      (ConcreteCategory.congr_hom (congrArg (fun f : F ⟶ T.X₃ ↦ f.hom.app U) ha) x)
    let m (U) : F.obj.obj U →+ T.X₁.obj.obj U := {
      toFun := l U
      map_zero' := hi U (by rw [hl,map_zero,map_zero])
      map_add' := fun x y ↦ hi U (by rw [hl,map_add,map_add,hl,hl]) }
    let b : F ⟶ T.X₁ := {
      hom := {
        app := fun U ↦ AddCommGrpCat.ofHom (m U)
        naturality := by
          intro U V i
          ext x
          apply hi V
          refine (hl V _).trans ?_
          exact (ConcreteCategory.congr_hom (a.hom.naturality i) x).trans
            ((congrArg (T.X₂.obj.map i) (hl U x).symm).trans
              (ConcreteCategory.congr_hom (T.f.hom.naturality i) (l U x)).symm) } }
    exact ⟨b, by ext U x; exact hl U x⟩
  refine ⟨T.exact_of_f_is_kernel (KernelFork.IsLimit.ofι _ _
    (fun a ha ↦ (lift a ha).choose) (fun a ha ↦ (lift a ha).choose_spec)
      (fun a ha b hb ↦ (cancel_mono T.f).mp (hb.trans (lift a ha).choose_spec.symm))),hm⟩

abbrev UnitGroup := Additive ℂˣ

def localExp (X : TopCat.{0}) : ShortComplex (AbSheaf X) :=
  ShortComplex.mk (coefficient X (fromInteger ℂ 1))
    (coefficient X AnnularExponential.expHom.toIntLinearMap) (by
      ext U x
      apply Subtype.ext
      funext y
      change Additive.ofMul (Exp (x.val y • (1 : ℂ))) = Additive.ofMul 1
      rw [zsmul_eq_mul,mul_one,exp_int])

theorem localExp_exact (X : TopCat.{0}) : (localExp X).ShortExact := by
  have h := exact_of_sections (localExp X) (by
    intro U x y h
    apply Subtype.ext
    funext p
    have he := congrArg (fun z : (locallyConstant X ℂ).group U.unop ↦ z.val p) h
    change x.val p • (1 : ℂ) = y.val p • (1 : ℂ) at he
    simpa only [zsmul_eq_mul,mul_one,Int.cast_inj] using he) (by
    intro U y hy
    refine ⟨⟨ANNS.LineClass.Difference.integerPart ∘ y.val, IsLocallyConstant.comp y.property ANNS.LineClass.Difference.integerPart⟩,?_⟩
    apply Subtype.ext
    funext p
    have he := congrArg (fun z : (locallyConstant X UnitGroup).group U.unop ↦ z.val p) hy
    change ANNS.LineClass.Difference.integerPart (y.val p) • (1 : ℂ) = y.val p
    rw [zsmul_eq_mul,mul_one]
    exact ANNS.LineClass.Difference.integerPart_eq (congrArg Additive.toMul he))
  refine ShortComplex.ShortExact.mk' h.1 h.2 ?_
  constructor
  intro F a b he
  ext U y
  let l (w : UnitGroup) := (exp_surjective w.toMul).choose
  let x : (locallyConstant X ℂ).group U.unop := ⟨l ∘ y.val, IsLocallyConstant.comp y.property l⟩
  have hx : (localExp X).g.hom.app U x = y := by
    apply Subtype.ext
    funext p
    exact congrArg Additive.ofMul (exp_surjective (y.val p).toMul).choose_spec
  rw [← hx]
  exact ConcreteCategory.congr_hom
    (congrArg (fun f : (localExp X).X₂ ⟶ F ↦ f.hom.app U) he) x

/-- The coefficient inclusion is injective already on each individual good cover. -/
theorem mini_exercise_3_88_i_good {ι : Type} {U : ι → Opens X}
    [Module.Finite ℤ (IntegralSingularHomology X 1)]
    [Module.IsTorsionFree ℤ (IntegralSingularHomology X 1)]
    (hu : iSup U = ⊤) (h : OrderedCech.TopologicalComparison.Good U) :
    Function.Injective (hm U (localExp X).f 2) := by
  intro a b hab
  apply (proposition_3_81_good hu h ℤ 2).injective
  apply mini_exercise_3_88_i_singular X
  exact (proposition_3_81_good_natural hu h (fromInteger ℂ 1) a).symm.trans
    ((congrArg (proposition_3_81_good hu h ℂ 2) hab).trans
      (proposition_3_81_good_natural hu h (fromInteger ℂ 1) b))

end ANNS.ChapterII.Transition
