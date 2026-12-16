module

public import ANNS.ChapterII.BundleSheafKernel

/-! # ANNS II.3.108. Identify the categorical kernel and prove exactness of the geometric sequence. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.BundleSections

open Descent.Frame InternalHom
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S}
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]

variable {P : Regular B V} {Q : Regular B W}
open scoped Classical

namespace Compatible
variable {b : Family V W} (hb : Compatible P Q b)
    (hp : Framed P) (hq : Framed Q)

theorem comp_zero : ι P b ≫ hb.map = 0 := by
  ext T s
  apply Q.ext
  intro x
  change Q.ev (hb.map.val.app (op T.unop) ((ι P b).val.app (op T.unop) s)) x = 0
  rw [hb.map_apply,ι_apply]
  exact ((kerRegular P b).ev s x).property

def kernelMap := kernel.lift hb.map (ι P b) hb.comp_zero

theorem kernel_section (h : Local P) (s : sec (kernel hb.map) T) :
    ∃ t : sec (kerRegular P b).sheaf T, hb.kernelMap.val.app (op T) t = s := by
  let u := (kernel.ι hb.map).val.app (op T) s
  have hu : hb.map.val.app (op T) u = 0 :=
    congrArg (fun f : kernel hb.map ⟶ Q.sheaf ↦ f.val.app (op T) s) (kernel.condition hb.map)
  have hu' : ∀ x : T, b x.val (P.ev u x) = 0 := fun x ↦
    (hb.map_apply u x).symm.trans (congrArg (fun z ↦ Q.ev z x) hu)
  obtain ⟨t,ht⟩ := lift_kernel h u hu'
  refine ⟨t,(SheafModules.mono_iff_sections_injective _ (kernel.ι hb.map)).mp
    inferInstance T ?_⟩
  exact (congrArg (fun f : (kerRegular P b).sheaf ⟶ P.sheaf ↦ f.val.app (op T) t)
    (kernel.lift_ι hb.map (ι P b) hb.comp_zero)).trans ht

theorem kernel_iso (h : Local P) : IsIso hb.kernelMap := by
  have : Epi hb.kernelMap := by
    apply (SheafModules.epi_iff_local_lifting _ _).mpr
    intro T s x hx
    exact ⟨T,le_rfl,hb.kernel_section h (resM le_rfl s),hx⟩
  have : Mono (hb.kernelMap ≫ kernel.ι hb.map) := by
    rw [kernelMap,kernel.lift_ι]
    exact mono_ι P b
  have := mono_of_mono hb.kernelMap (kernel.ι hb.map)
  exact isIso_of_mono_of_epi hb.kernelMap

def sequence := ShortComplex.mk (ι P b) hb.map hb.comp_zero

theorem exact (h : Local P) : hb.sequence.Exact := by
  let C := ShortComplex.mk (kernel.ι hb.map) hb.map (kernel.condition hb.map)
  let f : hb.sequence ⟶ C := {
    τ₁ := hb.kernelMap
    τ₂ := 𝟙 P.sheaf
    τ₃ := 𝟙 Q.sheaf
    comm₁₂ := by simp [C,sequence,kernelMap]
    comm₂₃ := by simp [C,sequence] }
  have := hb.kernel_iso h
  have : Epi f.τ₁ := inferInstanceAs (Epi hb.kernelMap)
  have : IsIso f.τ₂ := inferInstanceAs (IsIso (𝟙 P.sheaf))
  have : Mono f.τ₃ := inferInstanceAs (Mono (𝟙 Q.sheaf))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono f).mpr (ShortComplex.exact_kernel _)

include hp hq in
theorem shortExact (h : Local P) (hs : ∀ x, Function.Surjective (b x)) :
    hb.sequence.ShortExact :=
  ShortComplex.ShortExact.mk' (hb.exact h) (mono_ι P b) (hb.epi hp hq hs)

end Compatible

end ANNS.ChapterII.Ringed.BundleSections
