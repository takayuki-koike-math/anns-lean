module

public import Oka.HyperRowQuotient

/-! Right exact functors preserve an exact pair when the induced injection of the quotient stays monic. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C]
open ComposableArrows
variable {A B M : C} {f : A ⟶ B} {g : B ⟶ M} (t : (mk₂ f g).Exact)
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteColimits F]

theorem mapped_pair (m : Mono (F.map (consecutive t).f)) :
    (mk₂ (F.map f) (F.map g)).Exact := by
  have z : F.map f ≫ F.map g = 0 := by rw [← F.map_comp, consecutive_zero t, F.map_zero]
  change Mono (F.map (cokernel.desc f g (consecutive_zero t))) at m
  have w : cokernel.desc (F.map f) (F.map g) z =
      cokernelComparison f F ≫ F.map (cokernel.desc f g (consecutive_zero t)) := by
    apply (cancel_epi (cokernel.π (F.map f))).mp
    rw [cokernel.π_desc, ← assoc, π_comp_cokernelComparison, ← F.map_comp]
    exact congrArg (fun u => F.map u) (cokernel.π_desc f g (consecutive_zero t)).symm
  have m' : Mono (cokernel.desc (F.map f) (F.map g) z) := by
    rw [w]
    infer_instance
  exact ((ShortComplex.exact_iff_mono_cokernel_desc
    (ShortComplex.mk (F.map f) (F.map g) z)).mpr m').exact_toComposableArrows
end Oka.Grauert.Hyper.Exchange
