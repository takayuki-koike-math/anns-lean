module

public import ANNSUedaBridge.ClosedSteinChoose

/-! # ANNS IV.2.16. Lifting a prescribed finite section in a surjective tower -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

open ClosedFormal

theorem prescribe (X : ℕ → Sh R) (B : Opens R.space)
    (v : ∀ {i j : ℕ}, i ≤ j → (X j ⟶ X i))
    (unit : ∀ i, v (le_refl i) = 𝟙 _)
    (comp : ∀ {i j k} (d : i ≤ j) (e : j ≤ k), v e ≫ v d = v (d.trans e))
    (surj : ∀ i, Surjective ((v (Nat.le_succ i)).val.app (op B)))
    (n : ℕ) (z : Coherence.Sec (X n) B) :
    ∃ s : ∀ i, Coherence.Sec (X i) B, s n = z ∧
      ∀ {i j} (d : i ≤ j), (v d).val.app (op B) (s j) = s i := by
  let P (i) (w : Coherence.Sec (X i) B) := ∀ d : i ≤ n, w = (v d).val.app (op B) z
  have start : ∃ t, P 0 t := ⟨(v (Nat.zero_le n)).val.app (op B) z,fun _ => rfl⟩
  have step (i) (w : Coherence.Sec (X i) B) (hw : P i w) :
      ∃ y, P (i+1) y ∧ (v (Nat.le_succ i)).val.app (op B) y = w := by
    by_cases d : i+1 ≤ n
    · refine ⟨(v d).val.app (op B) z,fun _ => rfl,?_⟩
      exact (apply_comp (v d) _ _ (comp (Nat.le_succ i) d) B z).trans
        (hw ((Nat.le_succ i).trans d)).symm
    obtain ⟨y,e⟩ := surj i w
    exact ⟨y,fun h => (d h).elim,e⟩
  obtain ⟨s,p,q⟩ := choose_sections X B P v unit comp start step
  refine ⟨s,?_,q⟩
  have e := p n (le_refl n)
  rw [unit] at e
  exact e

end FormalModules

end ANNS.ChapterIV.SteinLimit
