module

public import ANNSUedaBridge.ClosedSteinSums

/-! # ANNS IV.2.17. Lifting the kernel of the horizontal restriction -/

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

theorem horizontal_zero {r : ℕ} {s : Fin r → Ringed.Sections R.space B}
    (g : Generators J s) (h : Intrinsic.IsFormal R)
    (hj : LocallyFinitelyGenerated J.asModule) (hs : SteinAt h B n)
    (z : sectionAt R n B) :
    (horizontal J n).val.app (op B) z = 0 ↔
      ∃ a : Fin r → sectionAt R n B, ∑ i, (show coeff R B from s i) • a i = z := by
  rw [horizontal_kernel,gen_span g h hj hs]
  exact in_span_iff (layer R n) s z

theorem sum_preimage (f : M ⟶ N) (l : Surjective (f.val.app (op B)))
    {r : ℕ} (s : Fin r → coeff R B) (t : Fin r → Coherence.Sec N B) :
    ∃ a : Fin r → Coherence.Sec M B,
      f.val.app (op B) (∑ i, s i • a i) = ∑ i, s i • t i := by
  choose a ha using fun i => l (t i)
  refine ⟨a,?_⟩
  change (f.val.app (op B)).hom (∑ i, s i • a i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (map_smul (f.val.app (op B)).hom (s i) (a i)).trans (congrArg (s i • ·) (ha i))

/-- On an open set carrying generators, the kernel also lifts between any
two Stein levels. No flatness or coherence of the formal ring is used. -/
theorem kernel_lift (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule)
    {r : ℕ} {s : Fin r → Ringed.Sections R.space B} (g : Generators J s) (d : m ≤ n)
    (u : SteinAt h B m) (v : SteinAt h B n) (z : sectionAt R m B)
    (hz : (horizontal J m).val.app (op B) z = 0) :
    ∃ y : sectionAt R n B, (horizontal J n).val.app (op B) y = 0 ∧
      (vertical R d).val.app (op B) y = z := by
  obtain ⟨a,ha⟩ := (horizontal_zero g h hj u z).mp hz
  obtain ⟨b,hb⟩ := sum_preimage (vertical R d) (vertical_surjective h d v) s a
  exact ⟨_,(horizontal_zero g h hj v _).mpr ⟨b,rfl⟩,hb.trans ha⟩


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
