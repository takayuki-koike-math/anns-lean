module

public import ANNSUedaBridge.GermTransport
public import ANNS.ChapterII.CompactTraceCocycle

/-! # ANNS IV.6.9. Realizations of inverse images by ambient germs. -/

@[expose] public section
open Set Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
namespace ANNS.ChapterIV.GermCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
attribute [local instance] has_ext

open TopCat.Presheaf
open ANNS.ChapterII.OrderedCech.Comparison.Trace
variable {X : TopCat.{0}} {Z : Set X} {E : Z → Type} [∀ p, AddCommGroup (E p)]
    {F : AbSheaf X} {P : Coeff E}

/-- A presentation of the inverse-image sheaf by families of ambient germs. -/
structure Realization (F : AbSheaf X) (P : Coeff E) where
  trace : ∀ U : Opens X, S F.obj U →+ P.group (tr Z U)
  res_val : ∀ {U V : Opens X} (h : U ≤ V) (a : S F.obj V)
    (p : Z) (hp : p.val ∈ U), (trace U (res F.obj h a)).val ⟨p,hp⟩ =
      (trace V a).val ⟨p,h hp⟩
  same : ∀ {U V : Opens X} (a : S F.obj U) (b : S F.obj V)
    (p : Z) (hp : p.val ∈ U) (hq : p.val ∈ V),
    (trace U a).val ⟨p,hp⟩ = (trace V b).val ⟨p,hq⟩ →
      germ F.obj U p.val hp a = germ F.obj V p.val hq b
  near : ∀ {W : Opens (TopCat.of Z)} (a : P.group W) (p : W),
    ∃ (U : Opens X) (_ : p.val.val ∈ U) (h : tr Z U ≤ W) (b : S F.obj U),
      ∀ q : tr Z U, (trace U b).val q = a.val ⟨q.val,h q.property⟩

namespace Realization
variable (D : Realization F P) {U V : Opens X} {W : Opens (TopCat.of Z)}

theorem same_iff (a : S F.obj U) (b : S F.obj V) (p : Z) (hp : p.val ∈ U) (hq : p.val ∈ V) :
    (D.trace U a).val ⟨p,hp⟩ = (D.trace V b).val ⟨p,hq⟩ ↔
      germ F.obj U p.val hp a = germ F.obj V p.val hq b := by
  refine ⟨D.same a b p hp hq,fun e => ?_⟩
  obtain ⟨T,hp',i,j,h⟩ := germ_eq F.obj p.val hp hq _ _ e
  rw [← D.res_val i.le a p hp',← D.res_val j.le b p hp']
  exact congrArg (fun s => (D.trace T s).val ⟨p,hp'⟩) h

theorem value_exists (p : Z) (x : ↥(stalk F.obj p.val : AddCommGrpCat.{0})) :
    ∃ v : E p, ∀ (V : Opens X) (h : p.val ∈ V) (a : S F.obj V),
      germ F.obj V p.val h a = x → (D.trace V a).val ⟨p,h⟩ = v := by
  obtain ⟨U,hp,s,rfl⟩ := exists_germ_eq F.obj x
  exact ⟨(D.trace U s).val ⟨p,hp⟩,fun _ h a => (D.same_iff a s p h hp).mpr⟩

def value (p : Z) (x : ↥(stalk F.obj p.val : AddCommGrpCat.{0})) : E p := (D.value_exists p x).choose

theorem value_germ (p : Z) (hp : p.val ∈ U) (s : S F.obj U) :
    D.value p (germ F.obj U p.val hp s) = (D.trace U s).val ⟨p,hp⟩ :=
  ((D.value_exists p (germ F.obj U p.val hp s)).choose_spec U hp s rfl).symm

theorem value_injective (p : Z) : Injective (D.value p) := by
  intro a b h
  obtain ⟨U,hp,s,rfl⟩ := exists_germ_eq F.obj a
  obtain ⟨V,hq,t,rfl⟩ := exists_germ_eq F.obj b
  rw [D.value_germ,D.value_germ] at h
  exact D.same s t p hp hq h

end Realization

end
end ANNS.ChapterIV.GermCohomology
