module

public import Oka.CechColumns
public import Oka.AbGlue

/-! Comparison of a short exact sequence with the first step of an injective resolution. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Relative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Cartan Resolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V W : Opens X} {C : ShortComplex (SheafOfModules.{0} R)}
variable {J : InjectiveResolution C.X₁}


structure Extension (C : ShortComplex (SheafOfModules.{0} R)) (J : InjectiveResolution C.X₁) where
  left : C.X₂ ⟶ term J 0
  right : C.X₃ ⟶ syz J 1
  source : C.f ≫ left = J.ι.f 0
  target : C.g ≫ right = left ≫ proj J 0

theorem exists_extension (h : C.ShortExact) (J : InjectiveResolution C.X₁) :
    Nonempty (Extension C J) := by
  have hm := h.mono_f
  let b : C.X₂ ⟶ term J 0 := Injective.factorThru (J.ι.f 0) C.f
  have hb : C.f ≫ b = J.ι.f 0 := Injective.comp_factorThru _ _
  have he : C.f ≫ b ≫ proj J 0 = 0 := by
    rw [← Category.assoc,hb]
    exact (row J 0).zero
  obtain ⟨d,hd⟩ := CokernelCofork.IsColimit.desc' h.gIsCokernel (b ≫ proj J 0) he
  exact ⟨b,d,hb,hd⟩

theorem exact_sections (h : C.ShortExact) (s : Sec C.X₂ U) (hs : action C.g U s = 0) :
    ∃ t : Sec C.X₁ U, action C.f U t = s := by
  let S := C.map (SheafOfModules.toSheaf R)
  have e := under_exact h
  exact TopCat.Sheaf.sections_exact_of_left_exact (X := TopCat.of X) (U := U) (S := S)
    e.exact e.mono_f (show ASec S.X₂ U from s) hs

variable (e : Extension C J)

theorem Extension.unique (h : C.ShortExact) (s t : Sec C.X₂ U)
    (hs : action C.g U s = action C.g U t) (ht : action e.left U s = action e.left U t) :
    s = t := by
  obtain ⟨a,ha⟩ := exact_sections h (s-t) (by rw [map_sub,hs,sub_self])
  have he : action (J.ι.f 0) U a = 0 := by
    rw [← e.source,← action_comp]
    exact (congrArg (action e.left U) ha).trans (by rw [map_sub,ht,sub_self])
  have hz : a = 0 := Cech.inj (inferInstanceAs (Mono (J.ι.f 0))) U
    (he.trans (map_zero _).symm)
  exact sub_eq_zero.mp (ha.symm.trans (hz ▸ map_zero _))

end Oka.Grauert.Relative
