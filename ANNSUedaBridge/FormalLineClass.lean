module

public import ANNSUedaBridge.FormalLineFamily

/-! # ANNS IV.6.1, IV.7.3. The completed class of a holomorphic line atlas and FPLB. -/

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

def completed (C : Set X) : Cech.Cocycle (E := ℂ × ℂ) C (P.patches C) := by
  refine ⟨fun i j => (P.overlap C i j).toCompletionUnit,?_⟩
  intro i j k p hi hj hk n
  let q := Ideal.Quotient.mk (ideal C p.val ^ (n+1))
  change q (P.coefficient i j p.val ⟨hi,hj⟩) * q (P.coefficient j k p.val ⟨hj,hk⟩) =
    q (P.coefficient i k p.val ⟨hi,hk⟩)
  rw [← map_mul,P.coefficient_law i j k _ ⟨⟨hi,hj⟩,hk⟩]

/-- Completion in the Picard group of the inverse limit of quotient sheaves. -/
def formalClass (hc : C ⊆ ⋃ i, U i) : LineClass (E := ℂ × ℂ) C :=
  Cech.toPicardHom C (P.patches C) (P.covers_patches hc)
    (Cech.classOf C (P.patches C) (P.completed C))

structure FormalFrame (C : Set X) where
  unit : ∀ i, (Completion (E := ℂ × ℂ) C (P.patches C i))ˣ
  eqn : UnitDescentEquation C (P.patches C) (P.completed C).val unit

theorem formal_iff (hc : C ⊆ ⋃ i, U i) :
    P.formalClass hc = 1 ↔ Nonempty (P.FormalFrame C) := by
  let φ := Cech.toPicardHom (E := ℂ × ℂ) C (P.patches C) (P.covers_patches hc)
  have hi : Injective φ := Cech.toPicardHom_injective _ _ _
  unfold formalClass
  rw [← map_one φ, hi.eq_iff,Cech.class_eq_one_iff]
  exact ⟨fun ⟨a,h⟩ => ⟨a,h⟩,fun ⟨f⟩ => ⟨f.unit,f.eqn⟩⟩

def FPLB (C : Set X) : Prop :=
  ∀ {J : Type} {U : J → Set X} (P : Line U) (hc : C ⊆ ⋃ i, U i),
    P.formalClass hc = 1 → P.TrivialNear C

theorem FPLB.trivial (h : FPLB C) (hc : C ⊆ ⋃ i, U i) (a : P.FormalFrame C) :
    P.TrivialNear C :=
  h P hc ((P.formal_iff hc).mpr ⟨a⟩)

end Line

end
end ANNS.ChapterIV.SmoothCurve
