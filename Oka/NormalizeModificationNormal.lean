module

public import Oka.NormalizeNormalDescent
public import Oka.NormalizeModificationTrivial

/-! For modifications with normal source, the descent locus equals the normal locus. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (h : IsModification u) (n : Normal B)

namespace IsModification

include h n

theorem descends_iff : DescendsAt u p ↔ NormalAt A p :=
  ⟨fun t => t.normal h.target h.source h.dense_normal_part n h.onto,h.descends⟩

theorem failure_eq : descentFailure u = exceptional A :=
  Set.ext fun _ => not_congr (h.descends_iff n)

theorem cokernel_support : moduleSupport (cokernel (pullUnit u)) = exceptional A :=
  (failure_support h.target h.source h.proper u).trans (h.failure_eq n)

theorem structure_iff : IsIso u.ringMap ↔ Normal A := by
  rw [structure_iso_iff u h.onto h.proper.isClosedMap,normal_iff_at]
  exact forall_congr' fun _ => h.descends_iff n

theorem iso_iff : IsoNear u p ↔ NormalAt A p ∧ (Fiber j p).Finite := by
  rw [isoNear_iff h.target h.source u h.proper h.onto,h.descends_iff n]

theorem noniso : {p | ¬IsoNear u p} = exceptional A ∪ {p | (Fiber j p).Infinite} := by
  rw [noniso_eq h.target h.source u h.proper h.onto,h.failure_eq n]

end IsModification

omit h n in
theorem IsNormalization.iso_iff (t : IsNormalization u) : IsoNear u p ↔ NormalAt A p :=
  (t.modification.iso_iff t.normal).trans (and_iff_left (t.finite.finite p))
end Oka.Grauert.Normalize
