module

public import ANNS.ChapterII.BundleSheafEpi

/-! # ANNS II.3.108. Sections of the fibrewise kernel with the induced regularity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry
open Filter Topology

namespace ANNS.ChapterII.Ringed.BundleSections

open Descent.Frame InternalHom
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S}
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]

variable {P : Regular B V} {Q : Regular B W}
open scoped Classical

variable (P : Regular B V) (b : Family V W)

def Local (P : Regular B V) : Prop :=
  ∀ (f g : ∀ x, V x) (x : S), P.good f x →
    (∀ᶠ y in 𝓝 x, f y = g y) → P.good g x

abbrev kerFamily : S → Type := fun x ↦ (b x).ker

def kerRegular : Regular B (kerFamily b) where
  good f x := P.good (fun z ↦ (f z).val) x
  zero := P.zero
  add h k := P.add h k
  smul h k := P.smul h k

def inclusion : Family (kerFamily b) V := fun x ↦ (b x).ker.subtype

theorem inclusion_good : Compatible (kerRegular P b) P (inclusion b) :=
  compatible_of_good (fun _ _ h ↦ h)

def ι : (kerRegular P b).sheaf ⟶ P.sheaf := Compatible.map (inclusion_good P b)

theorem ι_apply (s : sec (kerRegular P b).sheaf U) (x : U) :
    P.ev ((ι P b).val.app (op U) s) x = ((kerRegular P b).ev s x).val :=
  Compatible.map_apply (inclusion_good P b) s x

theorem mono_ι : Mono (ι P b) := by
  apply (SheafModules.mono_iff_sections_injective _ _).mpr
  intro T s t h
  apply (kerRegular P b).ext
  intro x
  apply Subtype.ext
  rw [← ι_apply,← ι_apply,h]

variable {P b}

theorem lift_kernel (h : Local P) (s : sec P.sheaf T)
    (hs : ∀ x : T, b x.val (P.ev s x) = 0) :
    ∃ t : sec (kerRegular P b).sheaf T, (ι P b).val.app (op T) t = s := by
  let t (x : T) : kerFamily b x.val := ⟨P.ev s x,hs x⟩
  suffices ht : (kerRegular P b).represents.sheafify.pred t from
    ⟨(show (kerRegular P b).sections T from ⟨t,ht⟩), P.ext (fun x ↦ ι_apply _ _ _ x)⟩
  intro x
  obtain ⟨D,hd,k,f,hf⟩ := (show P.sections T from s).property x
  let u (y : S) : kerFamily b y := if hy : y ∈ T then t ⟨y,hy⟩ else 0
  have eu (y : T) : u y.val = t y := dite_eq_left y.property
  refine ⟨D,hd,k,u,fun y ↦ ⟨h f (fun z ↦ (u z).val) y.val (hf y).1 ?_,eu (k y)⟩⟩
  filter_upwards [D.isOpen.mem_nhds y.property] with z hz
  exact (hf ⟨z,hz⟩).2.trans (congrArg Subtype.val (eu (k ⟨z,hz⟩))).symm

end ANNS.ChapterII.Ringed.BundleSections
