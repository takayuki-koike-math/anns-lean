module

public import Oka.HyperComparisonSequence

/-! A consecutive exact pair identifies the quotient by its first arrow with the kernel of the quotient by the second. -/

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

include t in
theorem consecutive_zero : f ≫ g = 0 :=
  t.toIsComplex.zero 0

def consecutive : ShortComplex C :=
  ShortComplex.mk (cokernel.desc f g (consecutive_zero t)) (cokernel.π g) (by
    apply (cancel_epi (cokernel.π f)).mp
    rw [← assoc, cokernel.π_desc, cokernel.condition, comp_zero])

theorem consecutive_short : (consecutive t).ShortExact := by
  have u : (ShortComplex.mk f g (consecutive_zero t)).Exact := t.exact 0
  have m : Mono (consecutive t).f := u.mono_cokernelDesc
  have e : Epi (consecutive t).g := inferInstanceAs (Epi (cokernel.π g))
  refine ShortComplex.ShortExact.mk ?_
  let V := ShortComplex.mk g (cokernel.π g) (cokernel.condition g)
  let p : V ⟶ consecutive t :=
    ShortComplex.homMk (cokernel.π f) (𝟙 _) (𝟙 _)
      (by change cokernel.π f ≫ cokernel.desc f g _ = g ≫ 𝟙 _; simp)
      (by change 𝟙 _ ≫ cokernel.π g = cokernel.π g ≫ 𝟙 _; simp)
  have : Epi p.τ₁ := inferInstanceAs (Epi (cokernel.π f))
  have : IsIso p.τ₂ := inferInstanceAs (IsIso (𝟙 M))
  have : Mono p.τ₃ := inferInstanceAs (Mono (𝟙 (cokernel g)))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono p).mp (ShortComplex.exact_cokernel g)
end Oka.Grauert.Hyper.Exchange
