module

public import ANNS.ChapterII.TransitionExact
public import ANNS.ChapterII.CechRefinementDescent

/-! # II.3.85 and Mini-Exercise II.3.88. Locally constant Čech cochains and flat atlases -/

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
attribute [local instance] has_ext
variable {X : TopCat.{0}}

open scoped Classical
variable {ι : Type} {U : ι → Opens X} {G : Type} [AddCommGroup G]

def value (a : A (GX X G) U 1) (i j : ι) (x : X) : G :=
  if h : x ∈ meet U ![i,j] then (a ![i,j]).val ⟨x,h⟩ else 0

theorem value_eq (a : A (GX X G) U 1) (t : Fin 2 → ι) (x : meet U t) :
    value a (t 0) (t 1) x.val = (a t).val x := by
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] := ⟨t 0,t 1,by funext k; fin_cases k <;> rfl⟩
  exact dite_eq_left x.property

theorem value_edge {W : Opens X} (a : A (GX X G) U 1)
    (i j : ι) (hi : W ≤ U i) (hj : W ≤ U j) (x : W) :
    value a i j x = (edge (GX X G).obj U a i j hi hj).val x := by
  have hx : x.val ∈ meet U ![i,j] := by
    intro k
    fin_cases k
    · exact hi x.property
    · exact hj x.property
  exact value_eq a ![i,j] ⟨x.val,hx⟩

theorem value_add (a : A (GX X G) U 1) (ha : d (GX X G) U 1 a = 0)
    (i j k : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    value a i j x + value a j k x = value a i k x := by
  let W := U i ⊓ U j ⊓ U k
  let w : W := ⟨x,⟨hi,hj⟩,hk⟩
  have f : W ≤ U i := inf_le_left.trans inf_le_left
  have g : W ≤ U j := inf_le_left.trans inf_le_right
  have h : W ≤ U k := inf_le_right
  rw [value_edge a i j f g w,value_edge a j k g h w,value_edge a i k f h w]
  exact congrArg (fun z : (locallyConstant X G).group W ↦ z.val w)
    (edge_add _ a ha i j k f g h)

theorem value_local (a : A (GX X G) U 1) (i j : ι) :
    IsLocallyConstant (fun x : ↥((U i : Set X) ∩ U j) ↦ value a i j x) := by
  let W := U i ⊓ U j
  let z := edge (GX X G).obj U a i j (W := W) inf_le_left inf_le_right
  change IsLocallyConstant (fun x : W ↦ value a i j x)
  rw [show (fun x : W ↦ value a i j x) = z.val from
    funext (value_edge a i j (W := W) inf_le_left inf_le_right)]
  exact z.property

def flatData (hu : iSup U = ⊤) (a : A (GX X UnitGroup) U 1)
    (ha : d (GX X UnitGroup) U 1 a = 0) : Cocycle ι X ℂˣ where
  U := sets U
  isOpen_U i := (U i).isOpen
  cover := covers hu
  transition i j x := (value a i j x).toMul
  continuousOn_transition i j := continuousOn_iff_continuous_domRestrict.mpr
    ((value_local a i j).comp Additive.toMul).continuous
  cocycle i j k x hi hj hk := congrArg Additive.toMul (value_add a ha i j k x hi hj hk)

theorem flatData_flat (hu : iSup U = ⊤) (a : A (GX X UnitGroup) U 1)
    (ha : d (GX X UnitGroup) U 1 a = 0) : (flatData hu a ha).IsFlat :=
  fun i j ↦ (value_local a i j).comp Additive.toMul

theorem closed_of_add (a : A (GX X G) U 1)
    (h : ∀ (i j k : ι) (x : X), x ∈ U i → x ∈ U j → x ∈ U k →
      value a i j x + value a j k x = value a i k x) :
    d (GX X G) U 1 a = 0 := by
  funext t
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, t = ![i,j,k] :=
    ⟨t 0,t 1,t 2,by funext l; fin_cases l <;> rfl⟩
  let W := meet U ![i,j,k]
  have f : W ≤ U i := fun _ hx ↦ hx 0
  have g : W ≤ U j := fun _ hx ↦ hx 1
  have l : W ≤ U k := fun _ hx ↦ hx 2
  apply Subtype.ext
  funext x
  have e := congrArg (fun z : (locallyConstant X G).group W ↦ z.val x)
    (OrderedCech.delta_one (GX X G).obj U a i j k f g l)
  refine e.trans ?_
  have H := h i j k x.val (f x.property) (g x.property) (l x.property)
  rw [value_edge a i j f g x,value_edge a j k g l x,value_edge a i k f l x] at H
  let v := TopologicalComparison.eval G x
  change v (edge _ _ a j k g l) - v (edge _ _ a i k f l) + v (edge _ _ a i j f g) = 0
  change v (edge _ _ a i j f g) + v (edge _ _ a j k g l) = v (edge _ _ a i k f l) at H
  rw [← H]
  abel

end ANNS.ChapterII.Transition
