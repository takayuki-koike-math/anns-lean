module

public import ANNSUedaBridge.FormalIVStageRings
public import ANNSUedaBridge.FormalIVStalkFormula

/-! # ANNS IV.2.14. Germs on a fixed finite level at interior points -/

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

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic


theorem stage_zero_near {n : ℕ} {s : Stage R K n} (hx : x ∈ K)
    (hz : stageEval n x hx s = 0) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ K, stageEval n y hy s = 0 := by
  obtain ⟨V,f,hv,he⟩ := stage_local s hx
  have hr : germAt R hv f ∈ (ideal R).atPoint x ^ (n+1) :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((he.self_of_nhds hx hv).symm.trans hz)
  filter_upwards [V.isOpen.mem_nhds hv,he,JetStage.nearby_power hv f hr] with y hy ht hp
  intro hk
  exact (ht hk hy).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (hp hy))

namespace Basis
variable (P : Basis R)

abbrev Stages (x : R.space) (n : ℕ) (i : P.Index x) := Stage R i.carrier n

def stageDiagram (x : R.space) (n : ℕ) : Neighborhoods (P.Stages x n) where
  cut := fun {i j} h => stageCut ((P.index_le i j).mp h) n
  same _ _ := rfl
  comp _ _ _ := rfl

def levelGerms (x : R.space) (n : ℕ) :
    (P.stageDiagram x n).Germs (Tower.Jet ((ideal R).atPoint x) n) where
  atPoint i := stageEval n x (interior_subset i.contains)
  agree _ _ := rfl
  cover := by
    intro z
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨V,hv,s,rfl⟩ := R.space.presheaf.exists_germ_eq u
    obtain ⟨i,hi⟩ := P.refine_open hv
    exact ⟨i,truncate R i.carrier n (toCompact hi s),rfl⟩
  vanish := by
    intro i s hz
    obtain ⟨V,he,ho,hv⟩ := eventually_nhds_iff.mp
      (stage_zero_near (interior_subset i.contains) (s := s) hz)
    obtain ⟨j,hj⟩ := P.refine_open (U := insideOpen i.carrier ⊓ ⟨V,ho⟩)
      (x := x) ⟨i.contains,hv⟩
    have sub : j.carrier ⊆ i.carrier := fun _ hy => interior_subset (hj hy).1
    exact ⟨j,(P.index_le i j).mpr sub,stage_ext fun y hy => he y (hj hy).2 (sub hy)⟩

end Basis
end Compact

end ANNS.ChapterIV.SteinLimit
