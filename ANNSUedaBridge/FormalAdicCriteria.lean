module

public import ANNSUedaBridge.FormalAdicRealization

/-! # ANNS IV.2.18. The finite and uniform lifting criteria on a common neighborhood -/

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

namespace OpenTower

/-- A single open set on which powers and all finite lifts can be
computed on sections. These conditions will follow from Cartan B. -/
structure Good (J : DefiningIdeal R) (B : Opens R.space) : Prop where
  finite : (J.onOpen B).FG
  powers : ∀ n : ℕ, (thick J n).onOpen B = (J.onOpen B) ^ (n+1)
  lifts : ∀ n : ℕ, Surjective ((thick J n).restriction B)

variable {W : Opens J.base} {s t : Model.Sec J W}

theorem project_eq_iff :
    project J n W s = project J n W t ↔
      ∀ q : W, level _ n (s.val q) = level _ n (t.val q) := by
  unfold project
  rw [RingHom.comp_apply, RingHom.comp_apply]
  change quotientSections J n _ _ = quotientSections J n _ _ ↔ _
  rw [(quotientSections J n _).injective.eq_iff]
  constructor
  · intro e q
    exact congrArg (fun z : JetStage.Sec J n (centerPre J n W) =>
      z.val ⟨centerPoint J n q.val, q.property⟩) e
  · intro e
    exact Subtype.ext (funext fun q => e ⟨center J n q.val, q.property⟩)

theorem project_down (e : project J n W s = project J n W t) (h : m ≤ n) :
    project J m W s = project J m W t := by
  apply project_eq_iff.mpr
  intro q
  rw [← compat (s.val q) h, ← compat (t.val q) h, project_eq_iff.mp e q]

theorem project_ext (e : ∀ n, project J n W s = project J n W t) : s = t :=
  Subtype.ext (funext fun q => Tower.ext fun n => project_eq_iff.mp (e n) q)

theorem project_zero_iff :
    project J n W s = 0 ↔ ∀ q : W, level _ n (s.val q) = 0 := by
  rw [← map_zero (project J n W),project_eq_iff]
  exact forall_congr' fun q => by
    change _ = level _ _ 0 ↔ _
    rw [map_zero]

theorem Good.finite_eq (g : Good J B) {a b : Ringed.Sections R.space B} :
    (thick J n).restriction B a = (thick J n).restriction B b ↔
      Tower.take (J.onOpen B) n a = Tower.take (J.onOpen B) n b := by
  rw [← sub_eq_zero, ← map_sub, DefiningIdeal.kernel_iff, g.powers]
  exact Ideal.Quotient.eq.symm

theorem Good.finite_match (g : Good J B) (z : Limit (J.onOpen B))
    (a : Ringed.Sections R.space B) :
    project J n (J.pre B) (realize J B z) = (thick J n).restriction B a ↔
      level _ n z = Tower.take _ n a := by
  obtain ⟨b,h⟩ := Ideal.Quotient.mk_surjective (level _ n z)
  rw [realize_project J B z h, g.finite_eq, ← h]

end OpenTower

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
