module

public import ANNSUedaBridge.FormalClosedStages
public import ANNSUedaBridge.AdicSheafIso

/-! # ANNS IV.2.17. Local cofinality of the inherited and intrinsic powers -/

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

open Cartier.Pullback

theorem nil_le (hs : D.support = Set.univ) (p : D.base)
    (e : ((Intrinsic.ideal D.object).atPoint p)^(n+1) = ⊥) :
    ((Intrinsic.ideal R).atPoint p.val)^(n+1) ≤ D.atPoint p.val := by
  rw [← intrinsic_image hs] at e
  unfold imageIdeal at e
  rw [extended_stalk,← Ideal.map_pow] at e
  intro a ha
  apply (D.germRestrict_ker p).le
  have q := Ideal.mem_map_of_mem (sharp D.inclusionMap p) ha
  exact (Ideal.mem_bot.mp (e.le q))

theorem finer_of_analytic (hs : D.support = Set.univ) (hd : IsComplexSpace D.object) :
    Model.Finer (Intrinsic.ideal R) D := by
  intro x
  let p := (FormalSpace.fullCenter D hs).symm x
  obtain ⟨n,v⟩ := FormalSpace.nilpotent_near hd (Intrinsic.coherent hd)
    (Intrinsic.support D.object) p
  refine ⟨n+1,?_⟩
  filter_upwards [((FormalSpace.fullCenter D hs).symm.continuous.tendsto x).eventually v]
    with y hy
  exact nil_le hs ((FormalSpace.fullCenter D hs).symm y) hy

theorem finer_inherited (J : DefiningIdeal R) :
    Model.Finer (inherited J) (Intrinsic.ideal J.object) :=
  fun _ => ⟨1,Eventually.of_forall fun p => by rw [pow_one]; exact inherited_le J p⟩

theorem thick_zero (J : DefiningIdeal R) : thick J 0 = J := by
  apply DefiningIdeal.ext_stalk
  intro p
  unfold thick
  rw [power_at,Nat.zero_add,pow_one]

theorem inherited_complex (h : Intrinsic.IsFormal R)
    (hj : LocallyFinitelyGenerated J.asModule) : IsComplexSpace (inherited J).object := by
  simpa only [thick_zero] using analytic h hj 0

theorem finer_intrinsic (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule) :
    Model.Finer (Intrinsic.ideal J.object) (inherited J) :=
  finer_of_analytic (inherited_support J) (inherited_complex h hj)

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
