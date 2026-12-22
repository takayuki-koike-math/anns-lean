module

public import ANNS.ChapterIII.LinearLocalSections

/-! # ANNS III.2.78. The section criterion of II.3.88 for sheaves of complex vector spaces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}
namespace HarmonicSequence

open Atlas ANNS.ChapterIII.Pluriharmonic
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped ComplexConjugate
attribute [local instance] OrderedCech.has_ext

variable {A : Atlas X} {U V : Opens X} {x : X} {f g : X → ℂ}

/-- The proof of Transition.exact_of_sections also gives a complex-linear kernel lift. -/
theorem linear_exact_of_sections (T : ShortComplex (X.Sheaf (ModuleCat.{0} ℂ)))
    (hi : ∀ U, Function.Injective (T.f.hom.app U))
    (he : ∀ U (y : T.X₂.obj.obj U), T.g.hom.app U y = 0 →
      ∃ x, T.f.hom.app U x = y) : T.Exact ∧ Mono T.f := by
  have hm : Mono T.f := by
    constructor
    intro F a b h
    ext U x
    exact hi U (ConcreteCategory.congr_hom
      (congrArg (fun f : F ⟶ T.X₂ ↦ f.hom.app U) h) x)
  have lift {F : X.Sheaf (ModuleCat.{0} ℂ)} (a : F ⟶ T.X₂) (ha : a ≫ T.g = 0) :
      ∃ b : F ⟶ T.X₁, b ≫ T.f = a := by
    choose l hl using fun U (x : F.obj.obj U) ↦ he U (a.hom.app U x)
      (ConcreteCategory.congr_hom (congrArg (fun f : F ⟶ T.X₃ ↦ f.hom.app U) ha) x)
    let m (U) : F.obj.obj U →ₗ[ℂ] T.X₁.obj.obj U := {
      toFun := l U
      map_smul' := fun c x ↦ hi U (by simp only [hl,map_smul,RingHom.id_apply])
      map_add' := fun x y ↦ hi U (by rw [hl,map_add,map_add,hl,hl]) }
    let b : F ⟶ T.X₁ := {
      hom := {
        app := fun U ↦ ModuleCat.ofHom (m U)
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

end HarmonicSequence

end ANNS.ChapterIII.ComplexGeometry
