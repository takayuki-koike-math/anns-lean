module

public import ANNS.ChapterII.FlatSequenceExactness

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Pass local image conditions to exactness of sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open TopCat.Presheaf OrderedCech
universe u
variable {X : TopCat.{u}} {F G H : AbSheaf X}


theorem sheaf_mono (f : F ⟶ G)
    (h : ∀ U, Function.Injective (f.hom.app (op U))) : Mono f where
  right_cancellation a b e := by
    ext U z
    apply h U.unop
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun f ↦ f.hom) e) U) z

theorem sheaf_epi (f : F ⟶ G)
    (h : ∀ (U : Opens X) (z : G.obj.obj (op U)) (x : X), x ∈ U →
      ∃ (V : Opens X) (_ : x ∈ V) (i : V ≤ U) (w : F.obj.obj (op V)),
        f.hom.app (op V) w = G.obj.map (homOfLE i).op z) : Epi f := by
  apply (epi_stalk_iff f).mpr
  intro x a
  obtain ⟨U,hu,z,rfl⟩ := exists_germ_eq G.obj a
  obtain ⟨V,hv,i,w,hw⟩ := h U z x hu
  refine ⟨germ F.obj V x hv w,?_⟩
  unfold onStalk
  rw [stalkFunctor_map_germ_apply,hw]
  exact germ_res_apply G.obj (homOfLE i) x hv z

theorem sheaf_exact (S : ShortComplex (AbSheaf X))
    (h : ∀ (U : Opens X) (z : S.X₂.obj.obj (op U)), S.g.hom.app (op U) z = 0 →
      ∀ x ∈ U, ∃ (V : Opens X) (_ : x ∈ V) (i : V ≤ U) (w : S.X₁.obj.obj (op V)),
        S.f.hom.app (op V) w = S.X₂.obj.map (homOfLE i).op z) : S.Exact := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  apply (ShortComplex.ab_exact_iff _).mpr
  intro a ha
  obtain ⟨U,hu,z,rfl⟩ := exists_germ_eq S.X₂.obj (x := x) a
  change (stalkFunctor AddCommGrpCat x).map S.g.hom (germ S.X₂.obj U x hu z) = 0 at ha
  rw [stalkFunctor_map_germ_apply] at ha
  obtain ⟨W,hw,i,j,he⟩ := germ_eq S.X₃.obj x hu hu
    (S.g.hom.app (op U) z) 0 (ha.trans (map_zero _).symm)
  have e : S.g.hom.app (op W) (S.X₂.obj.map i.op z) = 0 :=
    (ConcreteCategory.congr_hom (S.g.hom.naturality i.op) z).trans (he.trans (map_zero _))
  obtain ⟨V,hv,k,w,hw'⟩ := h W _ e x hw
  refine ⟨germ S.X₁.obj V x hv w,?_⟩
  change (stalkFunctor AddCommGrpCat x).map S.f.hom (germ S.X₁.obj V x hv w) = _
  rw [stalkFunctor_map_germ_apply,hw']
  exact (germ_res_apply S.X₂.obj (homOfLE k) x hv _).trans (germ_res_apply S.X₂.obj i x hw z)

end ANNS.ChapterII.LocalDeRham.LinearPull
