module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-! # ANNS II.3.47, II.3.108. Pull back a short exact sequence along a map into its quotient. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.YonedaExtension

open CategoryTheory.Abelian
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C]
    {S T R : ShortComplex C} {A B D : C} (h : S.ShortExact) (k : T.ShortExact)

variable (g : A ⟶ S.X₃)

def left : S.X₁ ⟶ pullback S.g g := pullback.lift S.f 0 (by rw [S.zero,zero_comp])

theorem left_fst : left g ≫ pullback.fst S.g g = S.f :=
  pullback.lift_fst _ _ _

theorem left_snd : left g ≫ pullback.snd S.g g = 0 :=
  pullback.lift_snd _ _ _

def seq : ShortComplex C := ShortComplex.mk (left g) _ (left_snd g)

def toSeq : seq g ⟶ S := ShortComplex.homMk (𝟙 _) (pullback.fst S.g g) g
  (by rw [Category.id_comp]; exact (left_fst g).symm) pullback.condition

include h

theorem exact : (seq g).ShortExact := by
  have := h.mono_f
  have := h.epi_g
  have ha : Mono (left g) := mono_of_mono_fac (left_fst g)
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ ?_) ha
    (epi_pullback_of_epi_f S.g g)
  let d {V : C} (b : V ⟶ pullback S.g g) (hb : b ≫ pullback.snd S.g g = 0) :=
    h.exact.lift (b ≫ pullback.fst S.g g) (by
      rw [Category.assoc,pullback.condition,← Category.assoc,hb,zero_comp])
  have he {V : C} (b : V ⟶ pullback S.g g) (hb : b ≫ pullback.snd S.g g = 0) :
      d b hb ≫ left g = b := by
    apply pullback.hom_ext
    · rw [Category.assoc,left_fst]
      exact h.exact.lift_f _ _
    · rw [Category.assoc,left_snd,comp_zero,hb]
  exact KernelFork.IsLimit.ofι (left g) (left_snd g) d he
    (fun b hb m hm ↦ (cancel_mono (left g)).mp (hm.trans (he b hb).symm))

end ANNS.ChapterII.YonedaExtension
