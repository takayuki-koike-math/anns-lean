module

public import Oka.GodementAcyclic

/-! The functor of all germs sends short exact sequences to short exact sequences on each open. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Godement
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V W : Opens X} (d : ℂ →+* Coeff R ⊤)
variable (M : SheafOfModules.{0} R) {N P : SheafOfModules.{0} R}

theorem support_eq : moduleSupport (sheaf d M) = moduleSupport M := by
  refine Subset.antisymm (support d M) (support_le ?_)
  intro U i s
  apply injective d M U
  rw [map_zero]
  exact zero_off (sheaf d M) i _

theorem retract [Injective M] : ∃ a : sheaf d M ⟶ M, insert d M ≫ a = 𝟙 M :=
  ⟨Injective.factorThru (𝟙 M) (insert d M),Injective.comp_factorThru _ _⟩

variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact)
include e

theorem exact (U : Opens X) :
    Function.Exact (action (map d C.f) U) (action (map d C.g) U) := by
  intro s
  constructor
  · intro hs
    have hx (x : U) : morph d x.val C.g (sections d C.X₂ U s x) = 0 := by
      rw [← map_apply,hs,map_zero]
      rfl
    choose t ht using fun x : U => ((ComplexStalk.short d x.val e).exact _).mp (hx x)
    refine ⟨(sections d C.X₁ U).symm t,(sections d C.X₂ U).injective ?_⟩
    funext x
    rw [map_apply,AddEquiv.apply_symm_apply,ht]
  rintro ⟨t,rfl⟩
  apply (sections d C.X₃ U).injective
  rw [map_zero]
  funext x
  rw [map_apply,map_apply]
  exact ((ComplexStalk.short d x.val e).exact _).mpr ⟨_,rfl⟩

theorem short (U : Opens X) :
    Function.Injective (action (map d C.f) U) ∧
    Function.Exact (action (map d C.f) U) (action (map d C.g) U) ∧
    Function.Surjective (action (map d C.g) U) := by
  refine ⟨?_,exact d e U,?_⟩
  · intro s t h
    apply (sections d C.X₁ U).injective
    funext x
    apply (ComplexStalk.short d x.val e).inj
    rw [← map_apply,← map_apply,h]
  intro s
  choose t ht using fun x : U => (ComplexStalk.short d x.val e).onto (sections d C.X₃ U s x)
  refine ⟨(sections d C.X₂ U).symm t,(sections d C.X₃ U).injective ?_⟩
  funext x
  rw [map_apply,AddEquiv.apply_symm_apply,ht]
end Oka.Grauert.Godement
