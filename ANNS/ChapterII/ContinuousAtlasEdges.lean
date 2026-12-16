module

public import ANNS.ChapterII.ContinuousChernClass
public import ANNS.ChapterII.CechRefinementDescent
public import ANNS.ChapterII.CechRefinementInjective
public import ANNS.ChapterI.GaugeClassification

/-! # ANNS II.3.86. Continuous transition functions as actual Čech 1-cocycles

The convention is that gᵢⱼ converts j-coordinates to i-coordinates.
The formulas also work for any abelian topological structure group.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical

namespace ANNS.ChapterII.ContinuousAtlas
open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison ExponentialSequence
attribute [local instance] has_ext

variable {X : TopCat.{0}} {ι κ τ : Type} {U : ι → Opens X} {V : κ → Opens X}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

abbrev sheaf (X : TopCat.{0}) (G : Type) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] := (continuousValues X (Additive G)).sheaf

abbrev opens (c : Cocycle ι X G) (i : ι) : Opens X := ⟨c.U i,c.isOpen_U i⟩

omit [IsTopologicalGroup G] in
theorem total (c : Cocycle ι X G) : iSup (opens c) = ⊤ :=
  top_unique (fun x _ ↦ Opens.mem_iSup.mpr (c.cover x))

def edges (c : Cocycle ι X G) : A (sheaf X G) (opens c) 1 := fun t ↦
  ⟨fun x ↦ Additive.ofMul (c.transition (t 0) (t 1) x.val),
    (c.continuousOn_transition _ _).comp_continuous continuous_subtypeVal
      (fun x ↦ ⟨x.property 0,x.property 1⟩)⟩

theorem closed (c : Cocycle ι X G) : d (sheaf X G) (opens c) 1 (edges c) = 0 := by
  funext t
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, t = ![i,j,k] :=
    ⟨t 0,t 1,t 2,by funext l; fin_cases l <;> rfl⟩
  let W := meet (opens c) ![i,j,k]
  have f : W ≤ opens c i := fun _ hx ↦ hx 0
  have g : W ≤ opens c j := fun _ hx ↦ hx 1
  have h : W ≤ opens c k := fun _ hx ↦ hx 2
  apply Subtype.ext
  funext x
  let v := fun z : (continuousValues X (Additive G)).group W ↦ z.val x
  refine (congrArg v (OrderedCech.delta_one _ _ (edges c) i j k f g h)).trans ?_
  let a := fun p q ↦ Additive.ofMul (c.transition p q x.val)
  have e : a i j + a j k = a i k :=
    congrArg Additive.ofMul (c.cocycle i j k _ (f x.property) (g x.property) (h x.property))
  change a j k - a i k + a i j = 0
  rw [← e]
  abel

def cech (c : Cocycle ι X G) : Global (sheaf X G) 1 :=
  leg (sheaf X G).obj 1 (total c) (cl (edges c) (closed c))

def extend {W : Opens X} (a : S (sheaf X G).obj W) (x : X) : G :=
  if h : x ∈ W then (a.val ⟨x,h⟩).toMul else 1

theorem extend_eq {W : Opens X} (a : S (sheaf X G).obj W) (x : W) :
    extend a x.val = (a.val x).toMul := dite_eq_left x.property

theorem extend_continuous {W : Opens X} (a : S (sheaf X G).obj W) :
    ContinuousOn (extend a) (W : Set X) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : Set.domRestrict (W : Set X) (extend a) = (fun x : W ↦ (a.val x).toMul) :=
    funext (extend_eq a)
  rw [he]
  exact a.property

def data (hu : iSup U = ⊤) (a : A (sheaf X G) U 1) (ha : d (sheaf X G) U 1 a = 0) :
    Cocycle ι X G where
  U := sets U
  isOpen_U i := (U i).isOpen
  cover := covers hu
  transition i j := extend (edge _ U a i j (W := U i ⊓ U j) inf_le_left inf_le_right)
  continuousOn_transition _ _ := extend_continuous _
  cocycle i j k x hi hj hk := by
    let W := U i ⊓ U j ⊓ U k
    have f : W ≤ U i := inf_le_left.trans inf_le_left
    have g : W ≤ U j := inf_le_left.trans inf_le_right
    have h : W ≤ U k := inf_le_right
    simp only [extend,dite_eq_left (show x ∈ U i ⊓ U j from ⟨hi,hj⟩),
      dite_eq_left (show x ∈ U j ⊓ U k from ⟨hj,hk⟩),dite_eq_left (show x ∈ U i ⊓ U k from ⟨hi,hk⟩)]
    exact congrArg (fun z : (continuousValues X (Additive G)).group W ↦
      (z.val ⟨x,⟨hi,hj⟩,hk⟩).toMul) (edge_add _ a ha i j k f g h)

theorem edges_data (hu : iSup U = ⊤) (a : A (sheaf X G) U 1)
    (ha : d (sheaf X G) U 1 a = 0) : edges (data hu a ha) = a := by
  funext t
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] := ⟨t 0,t 1,by funext k; fin_cases k <;> rfl⟩
  apply Subtype.ext
  funext x
  exact congrArg Additive.ofMul (extend_eq
    (edge _ U a i j (W := U i ⊓ U j) inf_le_left inf_le_right)
    ⟨x.val,x.property 0,x.property 1⟩)

theorem cech_data (hu : iSup U = ⊤) (a : A (sheaf X G) U 1)
    (ha : d (sheaf X G) U 1 a = 0) :
    cech (data hu a ha) = leg (sheaf X G).obj 1 hu (cl a ha) :=
  congrArg (leg (sheaf X G).obj 1 hu) (cl_eq_mk _ _ _ _ (edges_data hu a ha))

end ANNS.ChapterII.ContinuousAtlas
