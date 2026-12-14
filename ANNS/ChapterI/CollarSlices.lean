module

public import ANNS.ChapterI.OpenChartPreimageHomeomorph
public import ANNS.ChapterI.SmoothSingularEuclideanOpenComparison

/-! # Open cylinders in a topological collar and their restrictions -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open Set Function TopologicalSpace

namespace ANNS.Collar
open NativeCechForms

variable {M Y T : Type*} [TopologicalSpace M] [TopologicalSpace Y] [TopologicalSpace T]
    {D : Opens M} (e : D ≃ₜ Y × T)

def cylinder (V : Opens Y) : Opens M :=
  ⟨{x | ∃ hx : x ∈ D, (e ⟨x,hx⟩).1 ∈ V},by
    have h := D.isOpen.isOpenMap_subtypeVal _ (V.isOpen.preimage e.continuous.fst)
    convert h using 1
    ext x
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨⟨x,hx⟩,h,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩⟩

theorem cylinder_top : cylinder e ⊤=D :=
  le_antisymm (fun _ hx ↦ hx.choose) (fun _ hx ↦ ⟨hx,trivial⟩)

theorem cylinder_bot : cylinder e ⊥=⊥ :=
  le_antisymm (fun _ hx ↦ hx.choose_spec) bot_le

theorem cylinder_ambient {κ : Type*} (V : κ → Opens Y) :
    ambient (fun i ↦ cylinder e (V i))=cylinder e (ambient V) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨hi.choose,Opens.mem_iSup.mpr ⟨i,hi.choose_spec⟩⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hy
    exact Opens.mem_iSup.mpr ⟨i,hx,hi⟩

theorem cylinder_intersection {κ : Type*} (V : κ → Opens Y) (p : ℕ) (t : Fin (p+1) → κ) :
    intersection (fun i ↦ cylinder e (V i)) t=cylinder e (intersection V t) := by
  ext x
  constructor
  · intro hx
    exact ⟨(hx 0).choose,fun i ↦ (hx i).choose_spec⟩
  · rintro ⟨hx,h⟩ i
    exact ⟨hx,h i⟩

def cylinderEquiv (V : Opens Y) : cylinder e V ≃ₜ V × T where
  toFun x := (⟨(e ⟨x.val,x.property.choose⟩).1,x.property.choose_spec⟩,(e ⟨x.val,x.property.choose⟩).2)
  invFun z := ⟨(e.symm (z.1.val,z.2)).val,(e.symm (z.1.val,z.2)).property,by
    rw [Subtype.coe_eta,e.apply_symm_apply]
    exact z.1.property⟩
  left_inv x := Subtype.ext (congrArg (fun a : D ↦ a.val) (e.symm_apply_apply ⟨x.val,x.property.choose⟩))
  right_inv z := Prod.ext (Subtype.ext (congrArg (fun a : Y × T ↦ a.1) (e.apply_symm_apply (z.1.val,z.2))))
    (congrArg (fun a : Y × T ↦ a.2) (e.apply_symm_apply (z.1.val,z.2)))
  continuous_toFun := by
    have hc : Continuous (fun x : cylinder e V ↦ e ⟨x.val,x.property.choose⟩) :=
      e.continuous.comp (continuous_subtypeVal.subtype_mk _)
    exact (hc.fst.subtype_mk _).prodMk hc.snd
  continuous_invFun := by
    exact (continuous_subtypeVal.comp (e.symm.continuous.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))).subtype_mk _

variable (B : Opens M) (S : Set T) (h : ∀ x : D, x.val ∈ B ↔ (e x).2 ∈ S)

def cylinderSliceEquiv (V : Opens Y) : (cylinder e V ⊓ B : Opens M) ≃ₜ V × S where
  toFun x :=
    let y : D := ⟨x.val,x.property.1.choose⟩
    (⟨(e y).1,x.property.1.choose_spec⟩,⟨(e y).2,(h y).mp x.property.2⟩)
  invFun z :=
    let y := e.symm (z.1.val,z.2.val)
    ⟨y.val,⟨y.property,by
        change (e y).1 ∈ V
        rw [show e y=(z.1.val,z.2.val) from e.apply_symm_apply _]
        exact z.1.property⟩,(h y).mpr (by
          rw [show e y=(z.1.val,z.2.val) from e.apply_symm_apply _]
          exact z.2.property)⟩
  left_inv x := Subtype.ext (congrArg (fun a : D ↦ a.val) (e.symm_apply_apply ⟨x.val,x.property.1.choose⟩))
  right_inv z := Prod.ext (Subtype.ext (congrArg (fun a : Y × T ↦ a.1) (e.apply_symm_apply (z.1.val,z.2.val))))
    (Subtype.ext (congrArg (fun a : Y × T ↦ a.2) (e.apply_symm_apply (z.1.val,z.2.val))))
  continuous_toFun := by
    have hc : Continuous (fun x : (cylinder e V ⊓ B : Opens M) ↦ e ⟨x.val,x.property.1.choose⟩) :=
      e.continuous.comp (continuous_subtypeVal.subtype_mk _)
    exact (hc.fst.subtype_mk _).prodMk (hc.snd.subtype_mk _)
  continuous_invFun := by
    exact (continuous_subtypeVal.comp (e.symm.continuous.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd)))).subtype_mk _

end ANNS.Collar
