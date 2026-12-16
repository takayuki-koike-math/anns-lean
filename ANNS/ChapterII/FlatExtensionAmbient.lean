module

public import ANNS.ChapterII.FlatExtensionCocycle

/-! # II.3.117. Representing an atlas on an open neighborhood by ambient data -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
variable {X : TopCat.{0}}

namespace FlatClass
open OrderedCech.Comparison.Trace
namespace Extension
open scoped Classical
variable {ι : Type} {G : Type} [CommGroup G] [TopologicalSpace G]
    {Z : Set X} {N : Opens X} (c : Cocycle ι (TopCat.of N) G) (hc : c.IsFlat)

def ambient (i : ι) : Opens X :=
  ⟨Subtype.val '' c.U i,N.isOpen.isOpenMap_subtypeVal _ (c.isOpen_U i)⟩

theorem mem_ambient (i : ι) (x : N) : x.val ∈ ambient c i ↔ x ∈ c.U i := by
  constructor
  · rintro ⟨y,hy,e⟩
    exact (show y = x from Subtype.ext e) ▸ hy
  · exact fun h ↦ ⟨x,h,rfl⟩

theorem ambient_le (i : ι) : ambient c i ≤ N := by
  rintro x ⟨y,_,rfl⟩
  exact y.property

theorem ambient_total : iSup (ambient c) = N := by
  refine le_antisymm (iSup_le (ambient_le c)) ?_
  intro x hx
  obtain ⟨i,hi⟩ := c.cover ⟨x,hx⟩
  exact Opens.mem_iSup.mpr ⟨i,⟨x,hx⟩,hi,rfl⟩

theorem covers_subset (h : Z ⊆ N) : Z ⊆ (iSup (ambient c) : Opens X) := by
  rw [ambient_total]
  exact h

def pair (t : Fin 2 → ι) (x : meet (ambient c) t) : ↥(c.U (t 0) ∩ c.U (t 1)) := by
  let p : N := ⟨x.val,ambient_le c _ (x.property 0)⟩
  exact ⟨p,(mem_ambient c _ p).mp (x.property 0),(mem_ambient c _ p).mp (x.property 1)⟩

def ambientEdges : A (sheaf X G) (ambient c) 1 := fun t ↦
  ⟨fun x ↦ Additive.ofMul (c.transition (t 0) (t 1) (pair c t x).val),
    ((hc _ _).comp Additive.ofMul).comp_continuous (show Continuous (pair c t) from
      (continuous_subtypeVal.subtype_mk _).subtype_mk _)⟩

theorem ambient_value (i j : ι) (x : N) (hi : x.val ∈ ambient c i) (hj : x.val ∈ ambient c j) :
    value (ambientEdges c hc) i j x.val = Additive.ofMul (c.transition i j x) := by
  have hx : x.val ∈ meet (ambient c) ![i,j] := by
    intro k
    fin_cases k
    · exact hi
    · exact hj
  exact value_eq (ambientEdges c hc) ![i,j] ⟨x.val,hx⟩

theorem ambient_closed : d (sheaf X G) (ambient c) 1 (ambientEdges c hc) = 0 := by
  apply closed_of_add
  intro i j k x hi hj hk
  let p : N := ⟨x,ambient_le c i hi⟩
  rw [ambient_value c hc i j p hi hj,ambient_value c hc j k p hj hk,ambient_value c hc i k p hi hk]
  exact congrArg Additive.ofMul (c.cocycle i j k p ((mem_ambient c _ p).mp hi)
    ((mem_ambient c _ p).mp hj) ((mem_ambient c _ p).mp hk))

def ambientClass : Hc (sheaf X G) (ambient c) 1 :=
  cl (ambientEdges c hc) (ambient_closed c hc)

theorem cech_pullback (h : Z ⊆ N) :
    cech (c.pullback (along h)) (c.pullback_isFlat (along h) hc) =
      globalTrace Z (Additive G) 1 (covers_subset c h) (ambientClass c hc) := by
  let U := tr Z ∘ ambient c
  have hu := (tr_cover_iff Z (ambient c)).mpr (covers_subset c h)
  let r : OrderedCech.Refinement (family (c.pullback (along h))) U :=
    ⟨id,fun i x hx ↦ (mem_ambient c i (along h x)).mp hx⟩
  unfold cech ambientClass
  rw [← leg_apply _ _ _ hu r,cl_pull,globalTrace_cl]
  apply congrArg (leg (GX (TopCat.of Z) (Additive G)).obj 1 hu)
  refine cl_eq_mk _ _ _ _ ?_
  funext t
  exact (traceMap_apply Z (Additive G) (meet (ambient c) t) (ambientEdges c hc t)).symm

end Extension
end FlatClass
end ANNS.ChapterII.Transition
