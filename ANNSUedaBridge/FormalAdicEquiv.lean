module

public import ANNSUedaBridge.FormalAdicCriteria

/-! # ANNS IV.2.18. Taking sections of the completion on a good open set -/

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

open Tower
namespace FormalSpace
open JetStage

namespace OpenTower.Good

variable (g : Good J B)
include g

theorem unique : Injective (realize J B) := by
  intro z w e
  apply Tower.ext
  intro n
  obtain ⟨a,h⟩ := Ideal.Quotient.mk_surjective (level _ n w)
  have c := realize_project J B w h
  rw [← e] at c
  exact ((g.finite_match z a).mp c).trans h

theorem onto : Surjective (realize J B) := by
  intro s
  choose a ha using fun n => g.lifts n (project J n (J.pre B) s)
  have e (n) : project J n (J.pre B) (Model.restrictAnalytic J J.support B (a n)) =
      project J n (J.pre B) s := by rw [project_analytic,ha]
  have c (n m : ℕ) (d : m ≤ n) :
      lower (J.onOpen B) d (Tower.take _ n (a n)) = Tower.take _ m (a m) := by
    change Tower.take (J.onOpen B) m (a n) = _
    apply g.finite_eq.mp
    rw [← project_analytic, ← project_analytic]
    exact (project_down (e n) d).trans (e m).symm
  let z : Limit (J.onOpen B) := ⟨fun n => Tower.take _ n (a n),c⟩
  exact ⟨z, project_ext fun n => (realize_project J B z (a:=a n) (n:=n) rfl).trans (ha n)⟩

def equiv : Limit (J.onOpen B) ≃+* Model.Sec J (J.pre B) :=
  RingEquiv.ofBijective (realize J B) ⟨g.unique,g.onto⟩

/-- The result is on **sections over B**. No inverse limit is exchanged
with passage to a stalk. -/
def completionEquiv : AdicCompletion (J.onOpen B) (Ringed.Sections R.space B) ≃+*
    Model.Sec J (J.pre B) :=
  (Tower.identify _).trans g.equiv

theorem analytic (a : Ringed.Sections R.space B) :
    g.completionEquiv (algebraMap _ _ a) = Model.restrictAnalytic J J.support B a :=
  (congrArg (realize J B) (fromCompletion_of (J.onOpen B) a)).trans (realize_of J B a)

theorem zero (z : Limit (J.onOpen B)) (n : ℕ) :
    project J n (J.pre B) (realize J B z) = 0 ↔ level _ n z = 0 := by
  simpa only [map_zero] using g.finite_match (n:=n) z 0

theorem kernel (n : ℕ) :
    RingHom.ker (project J n (J.pre B)) =
      ((J.onOpen B) ^ (n+1)).map (Model.restrictAnalytic J J.support B) := by
  ext s
  obtain ⟨z,rfl⟩ := g.onto s
  have e : (realize J B).comp (Tower.of (J.onOpen B)) =
      Model.restrictAnalytic J J.support B := RingHom.ext (realize_of J B)
  rw [RingHom.mem_ker, g.zero, ← RingHom.mem_ker, kernel_level g.finite, ← e,
    ← Ideal.map_map, Ideal.mem_map_iff_of_surjective _ g.onto]
  exact ⟨fun hz => ⟨z,hz,rfl⟩,fun ⟨_,ht,eq⟩ => g.unique eq ▸ ht⟩

end OpenTower.Good

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
