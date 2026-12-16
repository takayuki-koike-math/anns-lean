module

public import ANNS.ChapterII.AdditiveLocalFunctions
public import ANNS.ChapterII.DegreeOneRefinementTest

/-! # ANNS Exercise II.3(iii). Two connected patches with a disconnected intersection -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech


namespace FourPoint

/-- Two closed poles and two open points specializing to both poles. -/
def Space := Bool ⊕ Bool

def pole (i : Bool) : Space := Sum.inl i
def pt (j : Bool) : Space := Sum.inr j

instance : TopologicalSpace Space where
  IsOpen s := ∀ i, pole i ∈ s → ∀ j, pt j ∈ s
  isOpen_univ := fun _ _ _ ↦ trivial
  isOpen_inter _ _ ha hb i hi j := ⟨ha i hi.1 j,hb i hi.2 j⟩
  isOpen_sUnion s h i hi j := by
    obtain ⟨U,hU,hi⟩ := Set.mem_sUnion.mp hi
    exact Set.mem_sUnion.mpr ⟨U,hU,h U hU i hi j⟩

abbrev X := TopCat.of Space

def V (i : Bool) : Opens X :=
  ⟨{x | ∀ k, x = pole k → k = i},fun _ _ _ _ h ↦ nomatch h⟩

theorem total : iSup V = ⊤ := by
  apply top_unique
  intro x _
  apply Opens.mem_iSup.mpr
  change Space at x
  unfold Space at x
  cases x with
  | inl i => exact ⟨i,fun _ h ↦ (Sum.inl.inj h).symm⟩
  | inr k => exact ⟨false,fun _ h ↦ nomatch h⟩

theorem contains (a b : Bool) : pt b ∈ V a := fun _ h ↦ nomatch h

theorem contains_pole (a : Bool) : pole a ∈ V a := fun _ h ↦ (Sum.inl.inj h).symm

/-- Integer functions constant on every minimal neighbourhood. -/
def Z : AddLocal X ℤ where
  pred {U} f := ∀ (i : Bool) (hi : pole i ∈ U) (k : Bool) (hk : pt k ∈ U),
    f ⟨pole i,hi⟩ = f ⟨pt k,hk⟩
  res e f hf i hi k hk := hf i (e.le hi) k (e.le hk)
  locality f hf i hi k _ := by
    obtain ⟨D,hD,e,he⟩ := hf ⟨pole i,hi⟩
    exact he i hD k (D.isOpen i hD k)
  zero_mem _ _ _ _ _ := rfl
  add_mem hf hg i hi k hk := congrArg₂ (· + ·) (hf i hi k hk) (hg i hi k hk)
  neg_mem hf i hi k hk := congrArg Neg.neg (hf i hi k hk)

abbrev F := Z.sheaf

def weight (j : Bool) : Space → ℤ
  | Sum.inr true => if j then 1 else 0
  | _ => 0

def cocycle : C F.obj V 1 := fun t ↦
  (⟨fun x ↦ weight (t 1) x.val - weight (t 0) x.val,by
    intro i hi k hk
    have he : t 0 = t 1 := ((hi 0 : pole i ∈ V (t 0)) i rfl).symm.trans
      ((hi 1 : pole i ∈ V (t 1)) i rfl)
    simp only [he,sub_self]⟩ : Z.group (meet V t))

end FourPoint

end OrderedCech

end ANNS.ChapterII
