module

public import ANNS.ChapterII.TransitionEdges
public import ANNS.ChapterII.CechGlobalComparison
public import ANNS.ChapterII.CechRefinementInjective

/-! # II.3.85. Abelian transitions, a change of charts and a Čech coboundary -/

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

namespace FlatClass
open scoped Classical
variable {ι κ : Type} {G : Type} [CommGroup G] [TopologicalSpace G]
    {U : ι → Opens X} {V : κ → Opens X}

abbrev family (c : Cocycle ι X G) (i : ι) : Opens X := ⟨c.U i,c.isOpen_U i⟩

theorem full (c : Cocycle ι X G) : iSup (family c) = ⊤ :=
  top_unique (fun x _ ↦ Opens.mem_iSup.mpr (c.cover x))

abbrev sheaf (X : TopCat.{0}) (G : Type) [CommGroup G] := GX X (Additive G)

def edges (c : Cocycle ι X G) (h : c.IsFlat) : A (sheaf X G) (family c) 1 := fun t ↦
  ⟨fun x ↦ Additive.ofMul (c.transition (t 0) (t 1) x.val),
    ((h _ _).comp Additive.ofMul).comp_continuous (show Continuous
      (fun x : meet (family c) t ↦ (⟨x.val,x.property 0,x.property 1⟩ :
        ↥(c.U (t 0) ∩ c.U (t 1)))) from continuous_subtypeVal.subtype_mk _)⟩

theorem edge_value (c : Cocycle ι X G) (h : c.IsFlat) (i j : ι) (x : X)
    (hi : x ∈ c.U i) (hj : x ∈ c.U j) :
    value (edges c h) i j x = Additive.ofMul (c.transition i j x) := by
  have hx : x ∈ meet (family c) ![i,j] := by
    intro k
    fin_cases k
    · exact hi
    · exact hj
  exact value_eq (edges c h) ![i,j] ⟨x,hx⟩

theorem closed (c : Cocycle ι X G) (h : c.IsFlat) :
    d (sheaf X G) (family c) 1 (edges c h) = 0 := by
  apply closed_of_add
  intro i j k x hi hj hk
  rw [edge_value c h i j x hi hj, edge_value c h j k x hj hk, edge_value c h i k x hi hk]
  exact congrArg Additive.ofMul (c.cocycle i j k x hi hj hk)

def cech (c : Cocycle ι X G) (h : c.IsFlat) : Global (sheaf X G) 1 :=
  leg (sheaf X G).obj 1 (full c) (cl (edges c h) (closed c h))

omit [TopologicalSpace G] in
def vertex (t : A (sheaf X G) U 0) (i : ι) (x : X) : G :=
  if hx : x ∈ U i then (point (sheaf X G).obj U t i le_rfl).val ⟨x,hx⟩ |>.toMul else 1

omit [TopologicalSpace G] in
theorem vertex_eq (t : A (sheaf X G) U 0) (i : ι) (x : U i) :
    vertex t i x = ((point (sheaf X G).obj U t i le_rfl).val x).toMul :=
  dite_eq_left x.property

omit [TopologicalSpace G] in
theorem vertex_local (t : A (sheaf X G) U 0) (i : ι) :
    IsLocallyConstant (fun x : U i ↦ vertex t i x) := by
  rw [show (fun x : U i ↦ vertex t i x) = Additive.toMul ∘
      (point (sheaf X G).obj U t i le_rfl).val from funext (vertex_eq t i)]
  exact IsLocallyConstant.comp (point (sheaf X G).obj U t i le_rfl).property _

omit [TopologicalSpace G] in
theorem vertex_delta (t : A (sheaf X G) U 0) (s : Fin 2 → ι) (x : meet U s) :
    ((d (sheaf X G) U 0 t s).val x).toMul =
      vertex t (s 1) x / vertex t (s 0) x := by
  obtain ⟨i,j,rfl⟩ : ∃ i j, s = ![i,j] := ⟨s 0,s 1,by funext k; fin_cases k <;> rfl⟩
  let W := meet U ![i,j]
  have f : W ≤ U i := fun _ hx ↦ hx 0
  have g : W ≤ U j := fun _ hx ↦ hx 1
  refine Eq.trans ?_ (congrArg₂ (· / ·) (vertex_eq t j ⟨x.val,g x.property⟩).symm
    (vertex_eq t i ⟨x.val,f x.property⟩).symm)
  exact congrArg (fun z : (locallyConstant X (Additive G)).group W ↦ (z.val x).toMul)
    (OrderedCech.delta_zero (sheaf X G).obj U t i j f g)

end FlatClass
end ANNS.ChapterII.Transition
