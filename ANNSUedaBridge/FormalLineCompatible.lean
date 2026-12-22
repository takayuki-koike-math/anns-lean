module

public import ANNSUedaBridge.FormalLineClass

/-! # ANNS IV.6.1, IV.7.3. From compatible holomorphic unit germs to a unit in the completion. -/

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
variable {V : Opens C}
abbrev Family (C : Set X) (V : Opens C) := GermUnitFamily (E := ℂ × ℂ) C V

/-- Vary the neighborhood and representative with the jet order. -/
def Compatible (A : ℕ → Family C V) : Prop :=
  ∀ m n, m ≤ n → ∀ p : V, (↑((A n).value p) : Stalk (p.val : X)) -
    ↑((A m).value p) ∈ ideal C (p.val : X) ^ (m+1)

variable {A : ℕ → Family C V}

theorem Compatible.inverse (h : Compatible A) : Compatible (fun n => (A n).inverse) := by
  intro m n hmn p
  let q := Ideal.Quotient.mk (ideal C (p.val : X) ^ (m+1))
  have he : Units.map q.toMonoidHom ((A n).value p) =
      Units.map q.toMonoidHom ((A m).value p) :=
    Units.ext (Ideal.Quotient.eq.mpr (h m n hmn p))
  have hi := congrArg Units.val (congrArg Inv.inv he)
  exact Ideal.Quotient.eq.mp hi

def Compatible.limit (h : Compatible A) : Completion (E := ℂ × ℂ) C V := by
  refine ⟨fun n => (A n).jet n,?_⟩
  intro m n hmn
  apply Subtype.ext
  funext p
  exact Ideal.Quotient.eq.mpr (h m n hmn p)

def Compatible.unit (h : Compatible A) : (Completion (E := ℂ × ℂ) C V)ˣ :=
  Units.mkOfMulEqOne h.limit h.inverse.limit (by
    apply Subtype.ext
    funext n
    have he := congrArg (fun s : Completion (E := ℂ × ℂ) C V => s.val n)
      (Units.mul_inv (A n).toCompletionUnit)
    exact he)

theorem Compatible.value (h : Compatible A) (n : ℕ) (p : V) :
    unitJetAt h.unit n p = Ideal.Quotient.mk _ (↑((A n).value p) : Stalk (p.val : X)) := rfl

end Line

end
end ANNS.ChapterIV.SmoothCurve
