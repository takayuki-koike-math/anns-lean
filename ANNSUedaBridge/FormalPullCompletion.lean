module

public import ANNSUedaBridge.FormalPullSections

/-! # ANNS IV.7.4. Natural isomorphism on completions, commuting with restriction and every projection. -/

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
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} 

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (ℂ × ℂ) Y]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y] {D : Set Y}
namespace Infinitesimal
variable {x : C} {y : D} {m n : ℕ}
namespace TowerIso
variable (T : TowerIso C D)

theorem truncate_sections (V : Opens D) (h : m ≤ n)
    (s : Section (E := ℂ × ℂ) D n V) :
    truncate C h (T.pre V) (T.sections V n s) = T.sections V m (truncate D h V s) := by
  apply Subtype.ext
  funext p
  exact T.natural m n h p.val (s.val (T.index V p))

theorem truncate_inverse (V : Opens D) (h : m ≤ n)
    (s : Section (E := ℂ × ℂ) C n (T.pre V)) :
    truncate D h V ((T.sections V n).symm s) =
      (T.sections V m).symm (truncate C h (T.pre V) s) := by
  apply (T.sections V m).injective
  rw [← T.truncate_sections,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]

def completion (V : Opens D) :
    Completion (E := ℂ × ℂ) D V ≃+* Completion (E := ℂ × ℂ) C (T.pre V) where
  toFun s := ⟨fun n => T.sections V n (s.val n),by
    intro m n h
    rw [T.truncate_sections,s.property m n h]⟩
  invFun s := ⟨fun n => (T.sections V n).symm (s.val n),by
    intro m n h
    rw [T.truncate_inverse,s.property m n h]⟩
  left_inv s := by
    apply Subtype.ext
    funext n
    exact (T.sections V n).symm_apply_apply (s.val n)
  right_inv s := by
    apply Subtype.ext
    funext n
    exact (T.sections V n).apply_symm_apply (s.val n)
  map_add' a b := by
    apply Subtype.ext
    funext n
    exact map_add (T.sections V n) (a.val n) (b.val n)
  map_mul' a b := by
    apply Subtype.ext
    funext n
    exact map_mul (T.sections V n) (a.val n) (b.val n)

theorem project_completion (V : Opens D) (s : Completion (E := ℂ × ℂ) D V) (n : ℕ) :
    project C (T.pre V) n (T.completion V s) = T.sections V n (project D V n s) := rfl

def inclusion {W V : Opens D} (i : W ⟶ V) : T.pre W ⟶ T.pre V :=
  homOfLE (show T.pre W ≤ T.pre V from fun _ h => i.le h)

theorem restrict_sections {W V : Opens D} (i : W ⟶ V) (n : ℕ)
    (s : Section (E := ℂ × ℂ) D n V) :
    restriction C n (T.inclusion i) (T.sections V n s) =
      T.sections W n (restriction D n i s) := rfl

theorem restrict_completion {W V : Opens D} (i : W ⟶ V)
    (s : Completion (E := ℂ × ℂ) D V) :
    completionRestriction C (T.inclusion i) (T.completion V s) =
      T.completion W (completionRestriction D i s) := rfl

end TowerIso

end Infinitesimal
end
end ANNS.ChapterIV.SmoothCurve
