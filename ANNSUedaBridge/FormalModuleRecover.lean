module

public import ANNSUedaBridge.FormalModuleLevels
public import ANNSUedaBridge.FormalModuleAction

/-! # ANNS IV.2.19. Recovering completed stalk elements from compatible values of analytic finite quotients -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

namespace Powers

abbrev atLevel (J : DefiningIdeal R) (M : Sh R) (x : R.space) (n : ℕ) :=
  onValue J (proj J M n) x

theorem down_level (d : m ≤ n) (z : AdicCompletion (J.atPoint x) (At M x)) :
    onValue J (down J M d) x (atLevel J M x n z) = atLevel J M x m z := by
  have e : (atMap (down J M d) x).comp (atMap (proj J M n) x) = atMap (proj J M m) x := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply,← comp_at,proj_down]
  exact (AdicCompletion.map_comp_apply _ _ _ z).trans
    (congrArg (fun f => AdicCompletion.map (J.atPoint x) f z) e)

variable (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
include h hj hm

theorem jointly_injective (z w : AdicCompletion (J.atPoint x) (At M x))
    (e : ∀ n, atLevel J M x n z = atLevel J M x n w) : z = w :=
  ModuleTower.ext fun n => (detects h hj hm x n z w).mp (e n)

theorem level_value (n : ℕ) (v : AdicCompletion (J.atPoint x) (At (quotient J M n) x)) :
    ∃ a : At M x, atLevel J M x n (AdicCompletion.of (J.atPoint x) _ a) = v := by
  obtain ⟨z,rfl⟩ := (complete_bijective (killed h hj hm x n)).2 v
  obtain ⟨a,rfl⟩ := at_surjective (proj J M n) x z
  exact ⟨a,rfl⟩

theorem recover_value
    (z : ∀ n, AdicCompletion (J.atPoint x) (At (quotient J M n) x))
    (e : ∀ n, onValue J (down J M (Nat.le_succ n)) x (z (n+1)) = z n) :
    ∃ t : AdicCompletion (J.atPoint x) (At M x), ∀ n, atLevel J M x n t = z n := by
  choose a v using fun n => level_value h hj hm n (z n)
  have c (n : ℕ) : a (n+1) - a n ∈ part (J.atPoint x) (At M x) n := by
    apply eq_reduce.mp
    apply (detects h hj hm x n (AdicCompletion.of _ _ (a (n+1))) (AdicCompletion.of _ _ (a n))).mp
    exact (down_level (Nat.le_succ n) _).symm.trans
      ((congrArg (onValue J (down J M (Nat.le_succ n)) x) (v (n+1))).trans
        ((e n).trans (v n).symm))
  obtain ⟨t,q,_⟩ := assemble (J.atPoint x) a c
  exact ⟨t,fun n => ((detects h hj hm x n t (AdicCompletion.of _ _ (a n))).mpr
    (q n)).trans (v n)⟩

end Powers

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
