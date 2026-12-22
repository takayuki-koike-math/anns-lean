module

public import ANNS.ChapterIII.UedaEdgeClass

/-! # ANNS III.2.204. Uniformly small real cocycle lifts for small changes of phase -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1820000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Cech

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {U : I → Opens X} {V : J → Opens X}

variable {a : Edges U Torus} {B : ℝ}

def vertices (U : I → Opens X) (u : I → Torus) : A (GX X Torus) U 0 :=
  fun t => ⟨fun _ => u (t 0),IsLocallyConstant.const _⟩

def adjust (a : Edges U Torus) (u : I → Torus) : Edges U Torus :=
  a + d (GX X Torus) U 0 (vertices U u)

theorem adjust_value (u : I → Torus) (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    Transition.value (adjust a u) i j x = Transition.value a i j x + (u j - u i) := by
  have hx : x ∈ meet U ![i,j] := by
    intro k
    fin_cases k
    · exact hi
    exact hj
  let y : meet U ![i,j] := ⟨x,hx⟩
  have e := Transition.FlatClass.vertex_delta (vertices U u) ![i,j] y
  have d₀ : (d (GX X Torus) U 0 (vertices U u) ![i,j]).val y = u j - u i :=
    Additive.toMul.injective (e.trans (congrArg₂ (· / ·)
      (Transition.FlatClass.vertex_eq (vertices U u) j (⟨x,hj⟩ : U j))
      (Transition.FlatClass.vertex_eq (vertices U u) i (⟨x,hi⟩ : U i))))
  rw [Transition.value,dite_eq_left hx,Transition.value,dite_eq_left hx]
  exact congrArg (fun w => (a ![i,j]).val y + w) d₀

theorem adjust_closed (ha : Closed a) (u : I → Torus) : Closed (adjust a u) := by
  apply Transition.closed_of_add
  intro i j k x hi hj hk
  rw [adjust_value u i j x hi hj,adjust_value u j k x hj hk,adjust_value u i k x hi hk,
    ← Transition.value_add a ha i j k x hi hj hk]
  abel

theorem adjust_class (h : iSup U = ⊤) (ha : Closed a) (u : I → Torus) :
    classOf h (adjust a u) (adjust_closed ha u) = classOf h a ha :=
  cohomologous h _ ha (vertices U u) (by unfold adjust; rw [add_sub_cancel_left])

def lift (b : Edges U Torus) : Edges U ℝ :=
  fun t => ⟨fun x => angle ((b t).val x),IsLocallyConstant.comp (b t).property angle⟩

theorem lift_value (b : Edges U Torus) (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    Transition.value (lift b) i j x = angle (Transition.value b i j x) := by
  have hx : x ∈ meet U ![i,j] := by
    intro k
    fin_cases k
    · exact hi
    exact hj
  rw [Transition.value,dite_eq_left hx,Transition.value,dite_eq_left hx]
  rfl

theorem lift_closed (ha : Closed a)
    (h : ∀ i j x, x ∈ U i → x ∈ U j → ‖transition a i j x - 1‖ ≤ 1) : Closed (lift a) := by
  apply Transition.closed_of_add
  intro i j k x hi hj hk
  rw [lift_value _ i j x hi hj,lift_value _ j k x hj hk,lift_value _ i k x hi hk,
    ← Transition.value_add a ha i j k x hi hj hk]
  exact angle_add (h i j x hi hj) (h j k x hj hk)
    (by rw [Transition.value_add a ha i j k x hi hj hk]; exact h i k x hi hk)

theorem lift_class (h : iSup U = ⊤) (ha : Closed a) (hl : Closed (lift a)) :
    onClass X turn (classOf h (lift a) hl) = classOf h a ha := by
  have e : cm U (change X turn) 1 (lift a) = a := by
    funext t
    apply Subtype.ext
    funext x
    exact turn_angle ((a t).val x)
  rw [change_class]
  exact congrArg (kappa (GX X Torus) 1 h) (cl_eq_mk _ _ _ _ e)

end ANNS.ChapterIII.UedaEstimate.Cech


