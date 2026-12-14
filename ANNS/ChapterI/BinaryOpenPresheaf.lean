module

public import ANNS.ChapterI.LinearOpenPresheafIntersection
public import ANNS.ChapterI.LinearOpenComplexMappingFiber

/-! # Binary gluing, separation and splitting for relative cochains -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.LinearOpenPresheaf

universe u v v'
variable {M : Type u} [TopologicalSpace M] (P : LinearOpenPresheaf.{u,v} M)

/-- The short exact sequence on any two open subsets, including empty ones. -/
structure Binary : Prop where
  empty : Subsingleton (P.obj ⊥)
  sep (U V : Opens M) (x y : P.obj (U ⊔ V)) :
    P.restriction U _ le_sup_left x=P.restriction U _ le_sup_left y →
    P.restriction V _ le_sup_right x=P.restriction V _ le_sup_right y → x=y
  glue (U V : Opens M) (x : P.obj U) (y : P.obj V) :
    P.restriction (U ⊓ V) U inf_le_left x=P.restriction (U ⊓ V) V inf_le_right y →
    ∃ z : P.obj (U ⊔ V), P.restriction U _ le_sup_left z=x ∧ P.restriction V _ le_sup_right z=y
  split (U V : Opens M) (z : P.obj (U ⊓ V)) :
    ∃ x : P.obj U, ∃ y : P.obj V,
      P.restriction (U ⊓ V) U inf_le_left x-P.restriction (U ⊓ V) V inf_le_right y=z

variable {P} {Q : LinearOpenPresheaf.{u,v'} M}

theorem Binary.prod (hP : P.Binary) (hQ : Q.Binary) : (P.prod Q).Binary where
  empty := by
    let := hP.empty
    let := hQ.empty
    exact inferInstanceAs (Subsingleton (P.obj ⊥ × Q.obj ⊥))
  sep U V x y h k := Prod.ext
    (hP.sep U V x.1 y.1 (congrArg Prod.fst h) (congrArg Prod.fst k))
    (hQ.sep U V x.2 y.2 (congrArg Prod.snd h) (congrArg Prod.snd k))
  glue U V x y h := by
    obtain ⟨a,ha,ha'⟩ := hP.glue U V x.1 y.1 (congrArg Prod.fst h)
    obtain ⟨b,hb,hb'⟩ := hQ.glue U V x.2 y.2 (congrArg Prod.snd h)
    exact ⟨(a,b),Prod.ext ha hb,Prod.ext ha' hb'⟩
  split U V z := by
    obtain ⟨a,b,h⟩ := hP.split U V z.1
    obtain ⟨x,y,k⟩ := hQ.split U V z.2
    exact ⟨(a,x),(b,y),Prod.ext h k⟩

theorem Binary.sep_of_eq (hP : P.Binary) {U V W : Opens M} (hu : U ≤ W) (hv : V ≤ W)
    (hw : W=U ⊔ V) (x y : P.obj W) (hx : P.restriction U W hu x=P.restriction U W hu y)
    (hy : P.restriction V W hv x=P.restriction V W hv y) : x=y := by
  subst W
  exact hP.sep U V x y hx hy

theorem Binary.glue_of_eq (hP : P.Binary) {U V W I : Opens M}
    (hu : U ≤ W) (hv : V ≤ W) (hi : I ≤ U) (hj : I ≤ V)
    (hw : W=U ⊔ V) (he : I=U ⊓ V)
    (x : P.obj U) (y : P.obj V) (h : P.restriction I U hi x=P.restriction I V hj y) :
    ∃ z : P.obj W, P.restriction U _ hu z=x ∧ P.restriction V _ hv z=y := by
  subst W I
  exact hP.glue U V x y h

theorem Binary.split_of_eq (hP : P.Binary) {U V I : Opens M} (hi : I ≤ U) (hj : I ≤ V)
    (he : I=U ⊓ V) (z : P.obj I) :
    ∃ x : P.obj U, ∃ y : P.obj V, P.restriction I U hi x-P.restriction I V hj y=z := by
  subst I
  exact hP.split U V z

theorem Binary.intersect (hP : P.Binary) (B : Opens M) : (P.intersect B).Binary where
  empty := by
    change Subsingleton (P.obj (⊥ ⊓ B))
    rw [bot_inf_eq]
    exact hP.empty
  sep U V x y h k := hP.sep_of_eq (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)
    (inf_sup_right U V B) x y h k
  glue U V x y h := hP.glue_of_eq (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)
    (inf_le_inf inf_le_left le_rfl) (inf_le_inf inf_le_right le_rfl)
    (inf_sup_right U V B) (by simp [inf_left_comm,inf_comm]) x y h
  split U V z := hP.split_of_eq (inf_le_inf inf_le_left le_rfl) (inf_le_inf inf_le_right le_rfl)
    (by simp [inf_left_comm,inf_comm]) z

open LinearOpenComplex

theorem binary_previous {K : ℕ → LinearOpenPresheaf.{u,v} M} (hK : ∀ p,(K p).Binary) (p : ℕ) :
    (previousPresheaf K p).Binary := by
  cases p with
  | zero =>
    have h (W : Opens M) : Subsingleton ((previousPresheaf K 0).obj W) := inferInstanceAs (Subsingleton PUnit)
    exact ⟨h _,fun _ _ _ _ _ _ ↦ Subsingleton.elim _ _,
      fun _ _ _ _ _ ↦ ⟨0,Subsingleton.elim _ _,Subsingleton.elim _ _⟩,
      fun _ _ _ ↦ ⟨0,0,Subsingleton.elim _ _⟩⟩
  | succ p =>
    exact ⟨(hK p).empty,(hK p).sep,(hK p).glue,(hK p).split⟩

end ANNS.LinearOpenPresheaf
