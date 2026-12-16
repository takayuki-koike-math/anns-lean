module

public import ANNS.ChapterI.FirstQuadrantMaps
public import ANNS.ChapterI.IntegralFirstQuadrantMaps

/-! # ANNS II.3.81–84. Transport of a total boundary across restriction of scalars. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.CechPeriod

open FirstQuadrant
variable {C B : ℕ → ℕ → Type} [∀ p q, AddCommGroup (C p q)] [∀ p q, Module ℂ (C p q)]
    [∀ p q, AddCommGroup (B p q)] (K : Diagram C) (L : Integral.FirstQuadrant.Diagram B)

def forget : Integral.FirstQuadrant.Diagram C where
  horizontal p q := (K.horizontal p q).restrictScalars ℤ
  vertical p q := (K.vertical p q).restrictScalars ℤ
  horizontal_square := K.horizontal_square
  vertical_square := K.vertical_square
  anticommute := K.anticommute

theorem forget_d (x : Ambient C) : (forget K).d x = K.d x := by
  funext p q
  cases p <;> cases q <;> rfl

theorem transport (f : Integral.FirstQuadrant.Hom (forget K) L) {m : ℤ}
    {a b : K.total.cycles m} {x y : L.total.cycles m}
    (ha : f.ambient a.val = x.val) (hb : f.ambient b.val = y.val)
    (e : K.total.classOf K.d_square m a = K.total.classOf K.d_square m b) :
    L.total.classOf L.d_square m x = L.total.classOf L.d_square m y := by
  obtain ⟨z,hz⟩ := (Submodule.Quotient.eq _).mp
    (show Submodule.Quotient.mk a = Submodule.Quotient.mk b from e)
  have he : K.d z.val = a.val - b.val := congrArg Subtype.val hz
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨⟨f.ambient z.val,f.ambient_total _ _ z.property⟩,Subtype.ext ?_⟩
  change L.d (f.ambient z.val) = x.val - y.val
  rw [f.ambient_d,forget_d,he,map_sub,ha,hb]

end ANNS.ChapterII.CechPeriod
