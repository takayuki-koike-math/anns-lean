module

public import ANNSUedaBridge.JetLiftLogFormula

/-! # ANNS IV.6.7. The complex algebra of global functions on a thickening. -/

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

namespace Line.GlobalJet
variable {m n k : ℕ} {J : Type} {Ω : Set X}

abbrev Space (C : Set X) (n : ℕ) := Section (E := ℂ × ℂ) C n ⊤

def ev (p : C) (n : ℕ) : Space C n →+* PointRing (E := ℂ × ℂ) C n p :=
  evaluation C n ⊤ ⟨p,trivial⟩

theorem ext {a b : Space C n} (h : ∀ p, ev p n a = ev p n b) : a = b := by
  apply Subtype.ext
  funext q
  exact h q.val

def const (C : Set X) (n : ℕ) : ℂ →+* Space C n where
  toFun z := representativeSection (Conormal.ScalarRepresentative.const C ⊤ z) n
  map_one' := by
    apply ext
    intro p
    exact ((Ideal.Quotient.mk _).comp (holomorphicConstant 𝓘(ℂ,ℂ × ℂ) {p.val})).map_one
  map_zero' := by
    apply ext
    intro p
    exact ((Ideal.Quotient.mk _).comp (holomorphicConstant 𝓘(ℂ,ℂ × ℂ) {p.val})).map_zero
  map_add' a b := by
    apply ext
    intro p
    exact ((Ideal.Quotient.mk _).comp (holomorphicConstant 𝓘(ℂ,ℂ × ℂ) {p.val})).map_add a b
  map_mul' a b := by
    apply ext
    intro p
    exact ((Ideal.Quotient.mk _).comp (holomorphicConstant 𝓘(ℂ,ℂ × ℂ) {p.val})).map_mul a b

scoped instance algebra (C : Set X) (n : ℕ) : Algebra ℂ (Space C n) :=
  (const C n).toAlgebra

theorem ev_const (p : C) (n : ℕ) (z : ℂ) :
    ev p n (const C n z) = Ideal.Quotient.mk _ (scalar p.val z) := rfl

theorem ev_smul (p : C) (n : ℕ) (z : ℂ) (s : Space C n) :
    ev p n (z • s) = Ideal.Quotient.mk _ (scalar p.val z) * ev p n s := by
  change ev p n (const C n z * s) = _
  rw [map_mul,ev_const]

def down (C : Set X) (h : m ≤ n) : Space C n →ₗ[ℂ] Space C m where
  toFun := truncate C h ⊤
  map_add' := map_add _
  map_smul' z s := by
    change truncate C h ⊤ (const C n z * s) = const C m z * truncate C h ⊤ s
    rw [map_mul]
    rfl

theorem ev_down (h : m ≤ n) (p : C) (s : Space C n) :
    ev p m (down C h s) = pointTruncate C h p (ev p n s) := rfl

theorem down_comp (h : k ≤ m) (g : m ≤ n) (s : Space C n) :
    down C h (down C g s) = down C (h.trans g) s := by
  apply ext
  intro p
  rw [ev_down,ev_down,ev_down]
  obtain ⟨_,he⟩ := Ideal.Quotient.mk_surjective (ev p n s)
  rw [← he]
  rfl

end Line.GlobalJet

end
end ANNS.ChapterIV.SmoothCurve
