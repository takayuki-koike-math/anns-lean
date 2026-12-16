module

public import Oka.DisjointSections
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.Exact

/-! Epimorphisms of module sheaves are exactly locally surjective maps on sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Transfer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open AnalyticSheaf SiteSections
variable {Y : Type} [TopologicalSpace Y] {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {I L K : Type}
variable {M N : SheafOfModules.{0} R} (a : M ⟶ N)

abbrev action (U : Opens Y) := (a.val.app (op U)).hom

theorem action_res (i : V ≤ U) (s : Sec M U) :
    action a V (rst M i s) = rst N i (action a U s) :=
  congrArg (fun g => g s) (a.val.naturality (homOfLE i).op)

def lifts (t : Sec N U) : Prop :=
  ∀ x ∈ U, ∃ (V : Opens Y) (i : V ≤ U), x ∈ V ∧ ∃ s : Sec M V,
    action a V s = rst N i t

theorem lifts.restrict {t : Sec N U} (h : lifts a t) (j : W ≤ U) : lifts a (rst N j t) := by
  intro x hx
  obtain ⟨V,i,hxV,s,hs⟩ := h x (j hx)
  refine ⟨V ⊓ W,inf_le_right,⟨hxV,hx⟩,rst M inf_le_left s,?_⟩
  rw [action_res,hs,rst_rst,rst_rst]

def localImage : N.Submodule where
  obj U := {
    carrier := {t | lifts a t}
    zero_mem' := fun x hx => ⟨_,le_rfl,hx,0,by simp⟩
    add_mem' := by
      intro s t hs ht x hx
      obtain ⟨V,i,hxV,b,hb⟩ := hs x hx
      obtain ⟨W,j,hxW,c,hc⟩ := ht x hx
      refine ⟨V ⊓ W,inf_le_left.trans i,⟨hxV,hxW⟩,
        rst M inf_le_left b + rst M inf_le_right c,?_⟩
      rw [map_add,action_res,action_res,hb,hc,rst_rst,rst_rst]
      unfold rst res
      rw [map_add]
    smul_mem' := by
      intro b t ht x hx
      obtain ⟨V,i,hxV,c,hc⟩ := ht x hx
      refine ⟨V,i,hxV,ρ R i b • c,?_⟩
      rw [map_smul,hc,rst_smul] }
  map := by
    intro U W j s hs
    exact lifts.restrict a hs j.unop.le
  isSheaf := by
    intro U s hs x hx
    obtain ⟨V,i,hi,hxV⟩ := hs x hx
    have hv : lifts a (rst N i.le s) := hi
    obtain ⟨W,j,hxW,b,hb⟩ := hv x hxV
    exact ⟨W,j.trans i.le,hxW,b,by rw [hb,rst_rst]⟩

def toLocalImage : M ⟶ (localImage a).toSheafOfModules where
  val := {
    app := fun U => ModuleCat.ofHom (X := M.val.obj U)
      (Y := (localImage a).toSheafOfModules.val.obj U)
      ((a.val.app U).hom.codRestrict ((localImage a).obj U) fun s x hx =>
        ⟨_,le_rfl,hx,s,(rst_id N _).symm⟩)
    naturality := by
      intro U V f
      ext s
      exact Subtype.ext (action_res a f.unop.le s) }

theorem epi_lifts (h : Epi a) (U : Opens Y) (s : Sec N U) : lifts a s := by
  let i := (localImage a).ι
  have fac : toLocalImage a ≫ i = a := by ext; rfl
  have he : Epi i := epi_of_epi_fac fac
  have hi := isIso_of_mono_of_epi i
  let b := action (inv i) U s
  have e : action i U b = s :=
    congrArg (fun g : N ⟶ N => action g U s) (IsIso.inv_hom_id i)
  rw [← e]
  exact (show (localImage a).toSubmodule.obj (op U) from b).property

theorem epi_of_lifts (h : ∀ (U : Opens Y) (s : Sec N U), lifts a s) : Epi a := by
  constructor
  intro P b c e
  ext U t
  choose V i hx s hs using fun x : U.unop => h _ t x x.property
  apply local_eq P i (fun x hz => ⟨⟨x,hz⟩,hx ⟨x,hz⟩⟩)
  intro x
  change rst P _ (action b U.unop t) = rst P _ (action c U.unop t)
  rw [← action_res,← action_res,← hs x]
  exact congrArg (fun g : M ⟶ P => action g (V x) (s x)) e

/-- Exactness via local lifting of sections annihilated by the second arrow. -/
theorem exact_iff (C : ShortComplex (SheafOfModules.{0} R)) :
    C.Exact ↔ ∀ (U : Opens Y) (t : Sec C.X₂ U), action C.g U t = 0 → lifts C.f t := by
  rw [C.exact_iff_epi_kernel_lift]
  let b := kernel.lift C.g C.f C.zero
  have fac (U : Opens Y) (s : Sec C.X₁ U) :
      kernelInclusion C.g U (action b U s) = action C.f U s :=
    congrArg (fun k : C.X₁ ⟶ C.X₂ => action k U s) (kernel.lift_ι C.g C.f C.zero)
  constructor
  · intro h U t ht x hx
    obtain ⟨z,hz⟩ := exists_kernelSection C.g U t ht
    obtain ⟨V,i,hxV,s,hs⟩ := epi_lifts b h U z x hx
    refine ⟨V,i,hxV,s,?_⟩
    rw [← fac,hs]
    unfold rst
    rw [kernelInclusion_res,hz]
  · intro h
    apply epi_of_lifts b
    intro U t x hx
    obtain ⟨V,i,hxV,s,hs⟩ := h U _ (kernelInclusion_condition C.g U t) x hx
    refine ⟨V,i,hxV,s,kernelInclusion_injective C.g V ?_⟩
    rw [fac,hs]
    exact (kernelInclusion_res C.g (homOfLE i) t).symm

end Oka.Transfer
