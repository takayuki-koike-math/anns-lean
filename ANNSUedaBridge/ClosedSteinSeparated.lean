module

public import ANNSUedaBridge.FormalClosedProposition
public import Mathlib.RingTheory.Filtration

/-! # ANNS IV.2.17. Injectivity on the closed subspace by Krull intersection -/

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

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

/-- Stalkwise detection by the whole tower of infinitesimal restrictions.
Finiteness follows from cyclicity, without a presentation for the ideal. -/
theorem krull (J : DefiningIdeal R) (x : R.space) (hn : IsNoetherianRing (LocalRing R x))
    (z : At (closedModule J) x) (hz : ∀ n, atMap (reduce J n) x z = 0) : z = 0 := by
  let I := (Intrinsic.ideal R).atPoint x
  have hi : I ≠ ⊤ := (Intrinsic.ideal R).mem_support.mp ((Intrinsic.support R).ge (mem_univ x))
  let : Module.Finite (LocalRing R x) (At (closedModule J) x) :=
    Module.Finite.of_surjective (readStalk J.inclusionMap x) (read_onto J.presentation x)
  rw [← Submodule.mem_bot (R := LocalRing R x),
    ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing I hi, Submodule.mem_iInf]
  rintro (_ | n)
  · rw [pow_zero, one_smul]
    exact Submodule.mem_top
  exact (reduce_kernel J n x z).mp (hz n)

/-- The injective half of IV.2.17 only uses the stalk assertion of IV.2.15
at points in the support of the chosen closed subspace. -/
theorem expand_injective (J : DefiningIdeal R)
    (hn : ∀ x ∈ J.support, IsNoetherianRing (LocalRing R x)) (B : Opens R.space) :
    Injective (expand J B) := by
  intro s t e
  apply sec_ext (M:=closedModule J) (B:=B)
  intro x b
  apply sub_eq_zero.mp
  by_cases hx : x ∈ J.support
  · apply krull J x (hn x hx)
    intro n
    have h := congrArg (component J n B) e
    rw [component_expand, component_expand] at h
    rw [map_sub, atGerm_map, atGerm_map, h, sub_self]
  obtain ⟨a,ha⟩ := read_onto J.presentation x
    (atGerm (closedModule J) b s - atGerm (closedModule J) b t)
  rw [← ha, read_ideal, J.off_support hx]
  exact Submodule.mem_top


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
