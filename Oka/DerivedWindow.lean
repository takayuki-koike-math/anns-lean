module

public import Oka.DerivedSequence

/-! The short exact quotient–kernel sequence extracted from five consecutive terms. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Horseshoe
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {P Q R U V : C} {a : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ U} {d : U ⟶ V}


theorem zero_kernel_iff (d : U ⟶ V) : IsZero (kernel d) ↔ Mono d := by
  refine ⟨fun h => ?_,fun _ => isZero_kernel_of_mono d⟩
  constructor
  intro X f g e
  have hz : (f - g) ≫ d = 0 := by rw [Preadditive.sub_comp,e,sub_self]
  apply sub_eq_zero.mp
  rw [← kernel.lift_ι d _ hz,h.eq_of_src (kernel.ι d) 0,comp_zero]

namespace ExactPair
variable (i : ExactPair a b) (j : ExactPair b c) (k : ExactPair c d)

def desc : cokernel a ⟶ R := cokernel.desc a b i.zero

def lift : R ⟶ kernel d := kernel.lift d c k.zero

@[reassoc (attr := simp)]
theorem π_desc : cokernel.π a ≫ i.desc = b := cokernel.π_desc _ _ _

@[reassoc (attr := simp)]
theorem lift_ι : k.lift ≫ kernel.ι d = c := kernel.lift_ι _ _ _

include j in
theorem left : ExactPair i.desc c := by
  have h : i.desc ≫ c = 0 := by rw [← cancel_epi (cokernel.π a),π_desc_assoc,j.zero,comp_zero]
  let e := ShortComplex.homMk (S₁ := ShortComplex.mk b c j.zero)
    (S₂ := ShortComplex.mk i.desc c h) (cokernel.π a) (𝟙 _) (𝟙 _)
    (by simp) (by simp)
  have : Epi e.τ₁ := inferInstanceAs (Epi (cokernel.π a))
  have : IsIso e.τ₂ := inferInstanceAs (IsIso (𝟙 R))
  have : Mono e.τ₃ := inferInstanceAs (Mono (𝟙 U))
  exact ⟨h,(ShortComplex.exact_iff_of_epi_of_isIso_of_mono e).mp j.exact⟩

include j in
theorem right : ExactPair b k.lift := by
  have h : b ≫ k.lift = 0 := by rw [← cancel_mono (kernel.ι d),assoc,lift_ι,j.zero,zero_comp]
  let e := ShortComplex.homMk (S₁ := ShortComplex.mk b k.lift h)
    (S₂ := ShortComplex.mk b c j.zero) (𝟙 _) (𝟙 _) (kernel.ι d)
    (by simp) (by simp)
  have : Epi e.τ₁ := inferInstanceAs (Epi (𝟙 Q))
  have : IsIso e.τ₂ := inferInstanceAs (IsIso (𝟙 R))
  have : Mono e.τ₃ := inferInstanceAs (Mono (kernel.ι d))
  exact ⟨h,(ShortComplex.exact_iff_of_epi_of_isIso_of_mono e).mpr j.exact⟩

def window := ShortComplex.mk i.desc k.lift ((i.left j).right k).zero

theorem shortExact : (window i j k).ShortExact where
  mono_f := (ShortComplex.exact_iff_mono_cokernel_desc _).mp i.exact
  epi_g := (ShortComplex.exact_iff_epi_kernel_lift _).mp k.exact
  exact := ((i.left j).right k).exact

include j k in
theorem comparison_iff : IsIso i.desc ↔ Mono d :=
  (shortExact i j k).isIso_f_iff.trans (zero_kernel_iff d)

end ExactPair

end Oka.Grauert.Horseshoe
