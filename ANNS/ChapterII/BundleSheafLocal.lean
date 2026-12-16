module

public import ANNS.ChapterII.BundleSheafEquivalence
public import ANNS.ChapterII.BundleSheafKernel

/-! # ANNS II.3.108. Detect regularity of a fibre map on local test sections. -/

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

open Filter Topology

theorem Regular.local_of_section (h : Local P) (s : sec P.sheaf U)
    (f : ∀ z, V z) (he : ∀ y : U, P.ev s y = f y.val) (x : S) (hx : x ∈ U) :
    P.good f x := by
  obtain ⟨T,ht,k,g,hg⟩ := (show P.sections U from s).property ⟨x,hx⟩
  apply h g f x (hg ⟨x,ht⟩).1
  filter_upwards [T.isOpen.mem_nhds ht] with y hy
  exact (hg ⟨y,hy⟩).2.trans (he (k ⟨y,hy⟩))

theorem Compatible.good {b : Family V W} (hb : Compatible P Q b) (h : Local Q)
    (f : ∀ z, V z) (hf : ∀ z ∈ U, P.good f z) (x : S) (hx : x ∈ U) :
    Q.good (fun y ↦ b y (f y)) x := by
  obtain ⟨s,hs⟩ := hb (P.sectionOf f hf)
  exact Regular.local_of_section h s _ hs x hx

theorem compatible_iff (h : Local Q) (b : Family V W) :
    Compatible P Q b ↔
    ∀ (U : Opens S) (f : ∀ z, V z), (∀ z ∈ U, P.good f z) →
      ∀ z ∈ U, Q.good (fun y ↦ b y (f y)) z := by
  refine ⟨fun hb _ _ ↦ hb.good h _,?_⟩
  intro he U s
  refine ⟨(show Q.sections U from ⟨fun x ↦ b x.val (P.ev s x),?_⟩),fun _ ↦ rfl⟩
  intro x
  obtain ⟨T,ht,k,f,hf⟩ := (show P.sections U from s).property x
  exact ⟨T,ht,k,fun z ↦ b z (f z),fun y ↦
    ⟨he T f (fun z hz ↦ (hf ⟨z,hz⟩).1) y.val y.property,congrArg (b y.val) (hf y).2⟩⟩

end ANNS.ChapterII.Ringed.BundleSections
