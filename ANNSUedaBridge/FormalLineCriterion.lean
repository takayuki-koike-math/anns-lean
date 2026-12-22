module

public import ANNSUedaBridge.FormalLineJets

/-! # ANNS IV.6.1, IV.7.3. The compatible-generator criterion (IV.6.6) in this surface setting. -/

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

set_option maxHeartbeats 460000
namespace Line
variable {J : Type} {U : J → Set X} (P : Line U)

variable {P} (s : P.CompatibleSections C)

theorem CompatibleSections.generates (h : (s.jet 0).Nonvanishing) (n : ℕ) :
    (s.jet n).Generates :=
  fun i => jet_unit ((s.jet n).part i) (s.nonvanishing h n i)

def CompatibleSections.entry (i : J) : Completion (E := ℂ × ℂ) C (P.patches C i) :=
  ⟨fun n => (s.jet n).part i,fun m n h => s.compat m n h i⟩

def CompatibleSections.inv (h : (s.jet 0).Nonvanishing) (i : J) :
    Completion (E := ℂ × ℂ) C (P.patches C i) := by
  let u := fun n => (s.generates h n i).unit
  refine ⟨fun n => (↑((u n)⁻¹) : Section (E := ℂ × ℂ) C n (P.patches C i)),?_⟩
  intro m n hmn
  let r := truncate (E := ℂ × ℂ) C hmn (P.patches C i)
  have he : Units.map r.toMonoidHom (u n) = u m := Units.ext (s.compat m n hmn i)
  exact congrArg Units.val (congrArg Inv.inv he)

def CompatibleSections.frame (h : (s.jet 0).Nonvanishing) : P.FormalFrame C where
  unit i := Units.mkOfMulEqOne (s.entry i) (s.inv h i) (by
    apply Subtype.ext
    funext n
    exact Units.mul_inv (s.generates h n i).unit)
  eqn i j p hi hj n := (s.jet n).eqn i j p hi hj

theorem CompatibleSections.frame_jet (h : (s.jet 0).Nonvanishing) (n : ℕ) :
    ((s.frame h).sections.jet n) = s.jet n := rfl

/-- Lemma IV.6.6 on a smooth ambient surface with its reduced vanishing ideal. -/
theorem lemma_6_6 (P : Line U) (hc : C ⊆ ⋃ i, U i) :
    P.formalClass hc = 1 ↔ ∃ s : P.CompatibleSections C, (s.jet 0).Nonvanishing := by
  rw [P.formal_iff hc]
  exact ⟨fun ⟨u⟩ => ⟨u.sections,(u.sections.jet 0).nonvanishing (u.generates 0)⟩,
    fun ⟨v,h⟩ => ⟨v.frame h⟩⟩

end Line

end
end ANNS.ChapterIV.SmoothCurve
