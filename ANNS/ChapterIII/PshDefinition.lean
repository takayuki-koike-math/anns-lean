module

public import ANNS.ChapterIII.PshReduction

/-! # ANNS III.2.87. All five variants of Definition III.2.87 on ANNS complex spaces, and the statement for a prescribed embedding. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

theorem reduced_closed (h : IsComplexSpace R) {P : Condition E} (hP : Restricts P)
    {v : R.space → E} :
    HasOn (base h) P v A ↔ ∀ p : (object R).space, topology R p ∈ A →
      ClosedExtension (red h) P (v ∘ topology R) p :=
  (on_reduction_set h).trans (closed_on hP)

theorem definition_2_87 (h : IsComplexSpace R) :
    PshOn (base h) u A ↔ ∀ p : (object R).space, topology R p ∈ A →
      ∃ (a : Space.Patch (red h) p) (Ω : Set (H a.dim)) (w : H a.dim → WithBot ℝ),
        IsOpen Ω ∧ a.ClosedIn Ω ∧ Psh Ω w ∧ EqOn (u ∘ topology R) (w ∘ a.j) a.base :=
  reduced_closed h restrict_ps

theorem definition_2_87_strict (h : IsComplexSpace R) :
    StrictPshOn (base h) u A ↔ ∀ p : (object R).space, topology R p ∈ A →
      ∃ (a : Space.Patch (red h) p) (Ω : Set (H a.dim)) (w : H a.dim → WithBot ℝ),
        IsOpen Ω ∧ a.ClosedIn Ω ∧ Strict.StrictOn Ω w ∧ EqOn (u ∘ topology R) (w ∘ a.j) a.base :=
  reduced_closed h restrict_strict

theorem definition_2_87_real (h : IsComplexSpace R) (l : ℕ∞ω) :
    CkOn (base h) l g A ↔ ∀ p : (object R).space, topology R p ∈ A →
      ClosedExtension (red h) (smooth l) (g ∘ topology R) p :=
  reduced_closed h (restrict_smooth l)

theorem definition_2_87_joint (h : IsComplexSpace R) (l : ℕ∞ω) :
    (CkPshOn (base h) l g A ↔ ∀ p : (object R).space, topology R p ∈ A →
      ClosedExtension (red h) (joint l ps) (g ∘ topology R) p) ∧
    (CkStrictOn (base h) l g A ↔ ∀ p : (object R).space, topology R p ∈ A →
      ClosedExtension (red h) (joint l strict) (g ∘ topology R) p) :=
  ⟨reduced_closed h (restrict_joint _ restrict_ps),reduced_closed h (restrict_joint _ restrict_strict)⟩

theorem embedding_independence (a : Space.Patch (base h) x) :
    (PshAt (base h) u x ↔ InPatch a ps u) ∧
    (StrictPshAt (base h) u x ↔ InPatch a strict u) ∧
    (CkAt (base h) l g x ↔ InPatch a (smooth l) g) ∧
    (CkPshAt (base h) l g x ↔ InPatch a (joint l ps) g) ∧
    (CkStrictAt (base h) l g x ↔ InPatch a (joint l strict) g) :=
  ⟨in_any stable_ps a,strict_any a,in_any (stable_smooth _) a,
    in_any (stable_joint _ stable_ps) a,strict_joint_any a⟩

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
