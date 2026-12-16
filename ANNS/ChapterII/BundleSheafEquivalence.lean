module

public import ANNS.ChapterII.BundleSheafEvaluate

/-! # ANNS II.3.108. The full and faithful sections construction for locally framed families. -/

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

namespace Framed
variable (hp : Framed P) (a : P.sheaf ⟶ Q.sheaf)

include hp in
theorem enough (x : S) (v : V x) :
    ∃ (T : Opens S) (hx : x ∈ T) (s : sec P.sheaf T), P.ev s ⟨x,hx⟩ = v := by
  obtain ⟨U,hx,I,_,⟨e⟩⟩ := hp x
  exact ⟨U,hx,e.constantSection le_rfl (e.read x v),e.left x hx v⟩

include hp in
theorem exists_at (x : S) :
    ∃ l : V x →ₗ[ℂ] W x, ∀ (T : Opens S) (hx : x ∈ T) (s : sec P.sheaf T),
      Q.ev (a.val.app (op T) s) ⟨x,hx⟩ = l (P.ev s ⟨x,hx⟩) := by
  obtain ⟨U,hx,I,hI,⟨e⟩⟩ := hp x
  let := Fintype.ofFinite I
  exact ⟨e.fiber a ⟨x,hx⟩,fun _ h s ↦ e.fiber_apply a s ⟨x,h⟩ hx⟩

def family : Family V W := fun x ↦ (hp.exists_at a x).choose

theorem family_apply (s : sec P.sheaf T) (x : T) :
    Q.ev (a.val.app (op T) s) x = hp.family a x.val (P.ev s x) :=
  (hp.exists_at a x.val).choose_spec T x.property s

theorem compatible : Compatible P Q (hp.family a) :=
  fun {_} s ↦ ⟨a.val.app _ s,hp.family_apply a s⟩

theorem map_family : Compatible.map (hp.compatible a) = a := by
  ext T s
  apply Q.ext
  intro x
  exact (Compatible.map_apply (hp.compatible a) s x).trans (hp.family_apply a s x).symm

theorem family_map {b : Family V W} (h : Compatible P Q b) : hp.family h.map = b := by
  funext x
  apply LinearMap.ext
  intro v
  obtain ⟨T,hx,s,hs⟩ := hp.enough x v
  exact (congrArg (hp.family h.map x) hs).symm.trans
    ((hp.family_apply h.map s ⟨x,hx⟩).symm.trans
      ((h.map_apply s ⟨x,hx⟩).trans (congrArg (b x) hs)))

def homEquiv (Q : Regular B W) :
    (P.sheaf ⟶ Q.sheaf) ≃ {b : Family V W // Compatible P Q b} where
  toFun a := ⟨hp.family a,hp.compatible a⟩
  invFun b := Compatible.map b.property
  left_inv := hp.map_family
  right_inv b := Subtype.ext (hp.family_map b.property)

end Framed

end ANNS.ChapterII.Ringed.BundleSections
