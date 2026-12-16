module

public import ANNS.ChapterII.CechLerayObstruction
public import ANNS.ChapterII.CechGlobalCoefficients

/-! # ANNS Exercise II.3. Uniqueness, naturality in the sheaf, and recovery after a second refinement. -/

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

theorem recover_kappa (hl : Leray F U) (hv : iSup V = ⊤) (z : Hc F V q) :
    kappa F q hl.1 (recover hl hv q z) = kappa F q hv z :=
  ConcreteCategory.congr_hom (back_comp hl hv q) z

theorem recover_iff (hl : Leray F U) (hv : iSup V = ⊤)
    (x : Hc F U q) (z : Hc F V q) :
    recover hl hv q z = x ↔ kappa F q hv z = kappa F q hl.1 x := by
  rw [← (leray_bijective hl q).1.eq_iff (a := recover hl hv q z), recover_kappa]

theorem recover_natural {G : AbSheaf X} (hl : Leray F U) (hk : Leray G U)
    (hv : iSup V = ⊤) (f : F ⟶ G) (z : Hc F V q) :
    recover hk hv q (hm V f q z) = hm U f q (recover hl hv q z) := by
  apply (leray_bijective hk q).1
  rw [recover_kappa,kappa_natural,kappa_natural,recover_kappa]

theorem recover_refine (hl : Leray F U) (hv : iSup V = ⊤)
    (hw : iSup W = ⊤) (r : Refinement V W) (z : Hc F V q) :
    recover hl hw q (onH F.obj r q z) = recover hl hv q z :=
  ConcreteCategory.congr_hom (back_refine hl hv hw r q) z

theorem recover_trans (hl : Leray F U) (hk : Leray F V)
    (hw : iSup W = ⊤) (z : Hc F W q) :
    recover hl hk.1 q (recover hk hw q z) = recover hl hw q z := by
  apply (leray_bijective hl q).1
  rw [recover_kappa,recover_kappa,recover_kappa]

theorem recover_right (r : Refinement U V) (hl : Leray F U) (hv : iSup V = ⊤)
    (h : Function.Injective (kappa F q hv)) (z : Hc F V q) :
    onH F.obj r q (recover hl hv q z) = z :=
  h ((kappa_refine r hl.1 hv _).trans (recover_kappa hl hv z))

/-- The inverse of the degree-one refinement isomorphism is independent of
the choice of refinement map, and is computed using the comparison maps. -/
def recoverOne (r : Refinement U V) (hl : Leray F U) (hv : iSup V = ⊤) :
    Hc F V 1 ≃+ Hc F U 1 where
  toFun := recover hl hv 1
  invFun := onH F.obj r 1
  left_inv := recover_right r hl hv (degree_one_inj F hv)
  right_inv := recover_apply r hl hv
  map_add' := map_add _

end ANNS.ChapterII.OrderedCech.Comparison
