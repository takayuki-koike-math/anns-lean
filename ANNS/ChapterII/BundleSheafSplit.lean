module

public import ANNS.ChapterII.BundleSheafSequence

/-! # ANNS II.3.108. Use the obstructions of the kernel bundle to lift the identity and evaluate on fibres. -/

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

include hq in
theorem rightInverse (s : Q.sheaf ⟶ P.sheaf) (hs : s ≫ hb.map = 𝟙 Q.sheaf)
    (x : S) : Function.RightInverse (hq.family s x) (b x) := by
  intro v
  obtain ⟨T,hx,t,ht⟩ := hq.enough x v
  rw [← ht,← hq.family_apply s t ⟨x,hx⟩,← hb.map_apply _ ⟨x,hx⟩]
  exact congrArg (fun f : Q.sheaf ⟶ Q.sheaf ↦ Q.ev (f.val.app (op T) t) ⟨x,hx⟩) hs

variable [T2Space S] [ParacompactSpace S] (part : B.toFunctionRegularity.Partitions)

include hp hq part in
theorem lift_identity (h : Local P) (hs : ∀ x, Function.Surjective (b x)) :
    ∃ s : Q.sheaf ⟶ P.sheaf, s ≫ hb.map = 𝟙 Q.sheaf :=
  proposition_3_108_sequence B part (C := hb.sequence) hq.finite (hb.shortExact hp hq h hs)

include hp hq part hb in
theorem proposition_3_108_fibers (h : Local P) (hs : ∀ x, Function.Surjective (b x)) :
    ∃ c : Family W V, Compatible Q P c ∧ ∀ x, Function.RightInverse (c x) (b x) := by
  obtain ⟨s,he⟩ := hb.lift_identity hp hq part h hs
  exact ⟨hq.family s,hq.compatible s,hb.rightInverse hq s he⟩

end Compatible

end ANNS.ChapterII.Ringed.BundleSections
