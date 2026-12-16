module

public import ANNS.ChapterII.CechBaseExt
public import ANNS.ChapterII.CechBaseCochain
public import ANNS.ChapterII.CechDerivedBoundary
public import ANNS.ChapterII.CompactGermContraction

/-! # ANNS II.3.79–81. The comparison commutes with exact inverse image in every degree and on every cover. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.BaseMap

universe u

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext enough
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens X} {n m : ℕ}
    {F F' : AbSheaf X} {G G' : AbSheaf Y} {B : AbSheaf Z}

attribute [local instance] left right additive

variable (f : Y ⟶ X)

theorem kappa_section (hu : iSup U = ⊤) (s : S F.obj ⊤) :
    kappa F 0 hu (cl (augmentation F U s) (augmentation_closed F U s)) =
      (atTop F).symm s := by
  rw [← aug_rep hu,kappa_zero]
  have h := ConcreteCategory.congr_hom
    (Iso.hom_inv_id_assoc (sectionsIso F hu) (sheafZero F).inv) s
  rw [ConcreteCategory.comp_apply] at h
  exact h

theorem extPull_zero (hu : iSup U = ⊤) (x : Hc F U 0) :
    extPull f F 0 (kappa F 0 hu x) =
      kappa ((inv f).obj F) 0 (cover f hu) (onCoh f (unit f F) U 0 x) := by
  obtain ⟨s,rfl⟩ := (ModuleCat.epi_iff_surjective (example_3_75 F U hu).hom).mp inferInstance x
  rw [aug_rep,cl_onC,kappa_section,extPull_sec]
  exact (kappa_section (F := (inv f).obj F) (cover f hu) (sec f (unit f F) ⊤ s)).symm.trans
    (congrArg (kappa ((inv f).obj F) 0 (cover f hu)) (cl_eq_mk _ _ _ _
      (augmentation_onC f (unit f F) U s).symm))

theorem cm_unit (k : F ⟶ F') (x : A F U n) :
    cm (family f U) ((inv f).map k) n (onC f (unit f F) U n x) =
      onC f (unit f F') U n (cm U k n x) :=
  (onC_square f (unit f F) (unit f F') k ((inv f).map k) ((adj f).unit.naturality k) x).symm

theorem extPull_step {T : ShortComplex (AbSheaf X)} (h : T.ShortExact)
    (hu : iSup U = ⊤) (a : A T.X₁ U (n+1))
    (ha : d T.X₁ U (n+1) a = 0) (b : A T.X₂ U n) (hb : d T.X₂ U n b = cm U T.f (n+1) a)
    (ih : ∀ z : Hc T.X₃ U n, extPull f T.X₃ n (kappa T.X₃ n hu z) =
      kappa ((inv f).obj T.X₃) n (cover f hu) (onCoh f (unit f T.X₃) U n z)) :
    extPull f T.X₁ (n+1) (kappa T.X₁ (n+1) hu (cl a ha)) =
      kappa ((inv f).obj T.X₁) (n+1) (cover f hu)
        (onCoh f (unit f T.X₁) U (n+1) (cl a ha)) := by
  rw [kappa_primitive h hu a ha b hb,extPull_delta,ih,cl_onC,cl_onC]
  symm
  refine boundary_lift (h.map_of_exact (inv f)) (cover f hu) _ _
    (onC f (unit f T.X₂) U n b) (cm_unit f T.g b) _ _ ?_
  exact (cm_unit f T.f a).trans ((congrArg (onC f (unit f T.X₂) U (n+1)) hb.symm).trans
    (d_onC f (unit f T.X₂) b).symm)

theorem extPull_kappa (hu : iSup U = ⊤) (x : Hc F U n) :
    extPull f F n (kappa F n hu x) =
      kappa ((inv f).obj F) n (cover f hu) (onCoh f (unit f F) U n x) := by
  induction n generalizing F with
  | zero => exact extPull_zero f hu x
  | succ n ih =>
    obtain ⟨a,ha,rfl⟩ := cl_surj x
    have hc : d (row F).X₂ U (n+1) (cm U (row F).f (n+1) a) = 0 := by
      rw [d_cm,ha,map_zero]
    obtain ⟨b,hb⟩ := Along.injective_exact (row F).X₂ _ hc
    exact extPull_step f (seq F) hu a ha b hb (ih (F := (row F).X₃))

end ANNS.ChapterII.OrderedCech.Comparison.BaseMap
