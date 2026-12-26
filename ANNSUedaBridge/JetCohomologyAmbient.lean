module

public import ANNSUedaBridge.JetCohomologyCover

/-! # ANNS IV.2.28. The first Mittag-Leffler condition and comparison on the ambient space -/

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
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}


variable {h : IsComplexSpace R} {T : StageSystem R} {U : ι → Opens R.space}

theorem lift_cochain (a : LocalConditions h T) (s : ∀ i, good h (U i))
    (p n : ℕ) (c : OrderedCech.Comparison.A ((underlying T).obj (op n)) U p) :
    ∃ b : OrderedCech.Comparison.A ((underlying T).obj (op (n+1))) U p,
      cm U ((underlying T).map (Towers.down n)) p b = c := by
  choose b hb using fun t : Fin (p+1) → ι => a.onto (intersection s t) n (c t)
  exact ⟨b,funext hb⟩

theorem ml_cochains (a : LocalConditions h T) (s : ∀ i, good h (U i)) (p : ℕ) :
    Towers.ML (underlying T ⋙ Towers.cochains U p) :=
  Towers.ml_of_surj _ (fun n c => lift_cochain a s p n c)

/-- Ambient comparison for any epimorphic sequence of coherent modules
with compact support. Neither the ambient space nor the union of the
supports is required to be compact. -/
theorem ambient (T : StageSystem R) (h : IsComplexSpace R)
    (k : ∀ i, Coherent (T.obj i))
    (e : ∀ n, Epi (Sequence.down T (Nat.le_succ n)))
    (c : ∀ i, IsCompact (Oka.Grauert.moduleSupport (T.obj i))) (q : ℕ) :
    IsIso (limit.post (underlying T) (groups R.space.toTopCat q)) := by
  have a := of_coherent h k e
  obtain ⟨U,b,s⟩ := cover h
  exact post_all (underlying T) U (leray_stages a b s) (leray_limit a b s)
    (ml_cochains a s) (ml_groups T h k c) q

end JetCohomology
end ANNS.ChapterIV.SteinLimit
