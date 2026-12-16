module

public import ANNS.ChapterII.IntrinsicElements

/-! # ANNS II.3.74. Read the boundary as the common differential, with no residual sign. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.CompactMV.Intrinsic

universe u
open HomologicalComplex
open MayerVietoris (signed)
namespace Elements

variable {Λ : Type u} [Ring Λ] {A B C D : CochainComplex (ModuleCat.{u} Λ) ℕ}
    (p : A ⟶ B) (r : A ⟶ C) (f : B ⟶ D) (g : C ⟶ D) (w : p ≫ f = r ≫ g)
    (h : (signed p r f g w).ShortExact)

theorem boundary (i : ℕ) (c : D.X i) (hc : D.d i (i+1) c = 0)
    (x : B.X i) (y : C.X i) (he : f.f i x - g.f i y = c) :
    ∃ (a : A.X (i+1)) (ha : A.d (i+1) (i+2) a = 0),
      p.f (i+1) a = B.d i (i+1) x ∧ r.f (i+1) a = C.d i (i+1) y ∧
      h.δ i (i+1) rfl (classOf D i c hc) = classOf A (i+1) a ha := by
  let S := signed p r f g w
  let b := pair (B := B) (C := C) i x y
  have hb : S.g.f i b = c := (desc f g i x y).trans he
  have eh := ((shortExact_iff_degreewise_shortExact S).mp h (i+1)).exact
  have hz : S.g.f (i+1) (S.X₂.d i (i+1) b) = 0 := by
    rw [← ConcreteCategory.comp_apply,← S.g.comm,ConcreteCategory.comp_apply,hb]
    exact hc
  obtain ⟨a,ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp eh _ hz
  refine ⟨a,h.d_eq_zero_of_f_eq_d_apply i (i+1) b a ha (i+2),?_,?_,
    h.δ_apply i (i+1) rfl c hc b hb a ha (i+2) (by simp)⟩
  · have e := (lift p r (i+1) a).symm.trans (ha.trans (d (B := B) (C := C) i x y))
    exact (fst (B := B) (C := C) _ _ _).symm.trans
      ((congrArg ((biprod.fst : B ⊞ C ⟶ B).f (i+1)) e).trans (fst (B := B) (C := C) _ _ _))
  · have e := (lift p r (i+1) a).symm.trans (ha.trans (d (B := B) (C := C) i x y))
    exact (snd (B := B) (C := C) _ _ _).symm.trans
      ((congrArg ((biprod.snd : B ⊞ C ⟶ C).f (i+1)) e).trans (snd (B := B) (C := C) _ _ _))

end Elements

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
