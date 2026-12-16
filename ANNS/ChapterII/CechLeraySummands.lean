module

public import ANNS.ChapterII.CechLerayRetraction

/-! # ANNS Exercise II.3(iii,v). The exact obstruction to surjectivity from a Leray cover. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison

universe u
attribute [local instance] has_ext
variable {X : TopCat.{u}} {ι κ τ : Type u} {F : AbSheaf X}
    {U : ι → Opens X} {V : κ → Opens X} {W : τ → Opens X} {q : ℕ}

abbrev recover (hl : Leray F U) (hv : iSup V = ⊤) (q : ℕ) :
    Hc F V q →+ Hc F U q :=
  (back hl hv q).hom

theorem recover_apply (r : Refinement U V) (hl : Leray F U) (hv : iSup V = ⊤)
    (x : Hc F U q) : recover hl hv q (onH F.obj r q x) = x :=
  back_apply r hl hv x

theorem recover_zero_iff (hl : Leray F U) (hv : iSup V = ⊤)
    (y : Hc F V q) :
    recover hl hv q y = 0 ↔ kappa F q hv y = 0 :=
  back_zero_iff hl hv y

/-- On the finer cover, the new summand consists precisely of classes
that vanish in derived cohomology. -/
def refinedSummands (r : Refinement U V) (hl : Leray F U) (hv : iSup V = ⊤) (q : ℕ) :
    Hc F V q ≃+ Hc F U q × (kappa F q hv).ker where
  toFun y := (recover hl hv q y,
    ⟨y - onH F.obj r q (recover hl hv q y), (recover_zero_iff hl hv _).mp (by
      rw [map_sub,recover_apply,sub_self])⟩)
  invFun p := onH F.obj r q p.1 + p.2.val
  left_inv y := by exact add_sub_cancel _ _
  right_inv p := by
    rcases p with ⟨x,⟨z,hz⟩⟩
    have e : recover hl hv q (onH F.obj r q x + z) = x := by
      rw [map_add,recover_apply,(recover_zero_iff hl hv z).mpr hz,add_zero]
    apply Prod.ext e
    apply Subtype.ext
    change onH F.obj r q x + z - onH F.obj r q (recover hl hv q (onH F.obj r q x + z)) = z
    rw [e,add_sub_cancel_left]
  map_add' x y := by
    apply Prod.ext (map_add (recover hl hv q) x y)
    apply Subtype.ext
    change x + y - onH F.obj r q (recover hl hv q (x+y)) =
      x - onH F.obj r q (recover hl hv q x) + (y - onH F.obj r q (recover hl hv q y))
    rw [map_add,map_add]
    abel

theorem refinedSummands_pull (r : Refinement U V) (hl : Leray F U)
    (hv : iSup V = ⊤) (x : Hc F U q) :
    refinedSummands r hl hv q (onH F.obj r q x) = (x,0) := by
  apply Prod.ext (recover_apply r hl hv x)
  apply Subtype.ext
  change onH F.obj r q x - onH F.obj r q (recover hl hv q (onH F.obj r q x)) = 0
  rw [recover_apply,sub_self]

end ANNS.ChapterII.OrderedCech.Comparison
