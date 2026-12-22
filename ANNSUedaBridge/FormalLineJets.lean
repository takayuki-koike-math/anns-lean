module

public import ANNSUedaBridge.FormalLineClass
public import ANNSUedaBridge.FormalLineReciprocal

/-! # ANNS IV.6.1, IV.7.3. Finite sections of the line and the truncations of a formal frame. -/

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

set_option maxHeartbeats 360000
namespace Line
variable {J : Type} {U : J → Set X} (P : Line U)

/-- A global section, in all the given local frames of the line at order n. -/
def jetLaw (C : Set X) (n : ℕ)
    (part : ∀ i, Section (E := ℂ × ℂ) C n (P.patches C i)) : Prop :=
  ∀ i j (p : C) (hi : p ∈ P.patches C i) (hj : p ∈ P.patches C j),
    (part i).val ⟨p,hi⟩ = Ideal.Quotient.mk (ideal C p.val ^ (n+1))
      (P.coefficient i j p.val ⟨hi,hj⟩) * (part j).val ⟨p,hj⟩

def JetSection (C : Set X) (n : ℕ) :=
  {part : ∀ i, Section (E := ℂ × ℂ) C n (P.patches C i) // P.jetLaw C n part}

variable {P} {m n : ℕ}

def JetSection.part (s : P.JetSection C n) :
    ∀ i, Section (E := ℂ × ℂ) C n (P.patches C i) := s.val

theorem JetSection.eqn (s : P.JetSection C n) : P.jetLaw C n s.part := s.property

def JetSection.Generates (s : P.JetSection C n) := ∀ i, IsUnit (s.part i)

def JetSection.Nonvanishing (s : P.JetSection C n) :=
  ∀ i (p : P.patches C i), pointValue (E := ℂ × ℂ) C n p.val ((s.part i).val p) ≠ 0

theorem JetSection.nonvanishing (s : P.JetSection C n) (h : s.Generates) :
    s.Nonvanishing := fun i p =>
  ((h i).map ((pointValue (E := ℂ × ℂ) C n p.val).comp (evaluation (E := ℂ × ℂ) C n (P.patches C i) p))).ne_zero

structure CompatibleSections {J : Type} {U : J → Set X} (P : Line U) (C : Set X) where
  jet : ∀ n, P.JetSection C n
  compat : ∀ m n (h : m ≤ n) i, truncate (E := ℂ × ℂ) C h (P.patches C i) ((jet n).part i) = (jet m).part i

def FormalFrame.sections (u : P.FormalFrame C) : P.CompatibleSections C where
  jet n := ⟨fun i => project (E := ℂ × ℂ) C (P.patches C i) n (u.unit i).val,
    fun i j p hi hj => u.eqn i j p hi hj n⟩
  compat _ _ h i := project_compatible C (P.patches C i) (u.unit i).val h

theorem FormalFrame.generates (u : P.FormalFrame C) (n : ℕ) :
    (u.sections.jet n).Generates :=
  fun i => (u.unit i).isUnit.map (project (E := ℂ × ℂ) C (P.patches C i) n)

theorem CompatibleSections.nonvanishing (s : P.CompatibleSections C)
    (h : (s.jet 0).Nonvanishing) (n : ℕ) : (s.jet n).Nonvanishing := by
  intro i p
  have he := h i p
  rw [← s.compat 0 n (Nat.zero_le _) i] at he
  rw [← pointValue_truncate (E := ℂ × ℂ) C (Nat.zero_le n)]
  exact he

end Line

end
end ANNS.ChapterIV.SmoothCurve
