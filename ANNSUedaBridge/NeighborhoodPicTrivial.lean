module

public import ANNSUedaBridge.NeighborhoodPicCompletion

/-! # ANNS IV.6.9, IV.7.3. An analytic frame gives a formal frame on the same cover. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

namespace Line
variable {J : Type} {U : J → Set X} (P : Line U)

def Frame.onCenter {V : Set X} (f : P.Frame V) (hV : IsOpen V) (hc : C ⊆ V)
    (i : J) : GermUnitFamily (E := ℂ × ℂ) C (P.patches C i) :=
  family _ (U i ∩ V) ((P.isOpen i).inter hV) (f.a i) (f.hol i) (f.ne i)
    (fun p => ⟨p.property,hc p.val.property⟩)

def Frame.complete {V : Set X} (f : P.Frame V) (hV : IsOpen V) (hc : C ⊆ V) :
    P.FormalFrame C where
  unit i := (f.onCenter P hV hc i).toCompletionUnit
  eqn := by
    intro i j p hi hj n
    have h : ((f.onCenter P hV hc i).value ⟨p,hi⟩).val =
        P.coefficient i j p.val ⟨hi,hj⟩ * ((f.onCenter P hV hc j).value ⟨p,hj⟩).val := by
      apply Subtype.ext
      apply Filter.Germ.coe_eq.mpr
      change ∀ᶠ y in 𝓝ˢ ({p.val} : Set X), f.a i y = P.g i j y * f.a j y
      rw [nhdsSet_singleton]
      filter_upwards [(((P.isOpen i).inter (P.isOpen j)).inter hV).mem_nhds
        (show p.val ∈ U i ∩ U j ∩ V from ⟨⟨hi,hj⟩,hc p.property⟩)] with y hy
      exact f.eqn i j y hy
    let q := Ideal.Quotient.mk (ideal C p.val ^ (n+1))
    exact (congrArg q h).trans (map_mul q _ _)

theorem formal_of_trivial (hc : C ⊆ ⋃ i, U i) (h : P.TrivialNear C) : P.formalClass hc = 1 := by
  obtain ⟨V,hV,hcV,_,⟨f⟩⟩ := h
  exact (P.formal_iff hc).mpr ⟨f.complete P hV hcV⟩

end Line

end
end ANNS.ChapterIV.SmoothCurve
