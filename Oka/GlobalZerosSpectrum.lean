module

public import Oka.GlobalZerosMaximal

/-! Points of the Remmert reduction correspond to finitely generated maximal ideals. The remaining maximal ideals occur exactly on noncompact spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (H : Convexity.Convex A) (a : Atlas A)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem same_ideal (a : Atlas A) (x y : X) :
    pointIdeal A x = pointIdeal A y ↔ Convexity.point A x = Convexity.point A y := by
  rw [Convexity.same]
  constructor
  · intro e f
    have h : f - a.scalars (A.val f x) ∈ pointIdeal A x := by
      rw [pointIdeal,RingHom.mem_ker,map_sub,a.ev_scalars,sub_eq_zero]
      rfl
    rw [e,pointIdeal,RingHom.mem_ker,map_sub,a.ev_scalars,sub_eq_zero] at h
    exact h.symm
  intro h
  ext g
  change A.val g x = 0 ↔ A.val g y = 0
  rw [h g]

include H a

def points (H : Convexity.Convex A) (a : Atlas A) :
    Convexity.Space A ≃ {I : Ideal A.Global // I.IsMaximal ∧ I.FG} := by
  let e (z : Convexity.Space A) : {I : Ideal A.Global // I.IsMaximal ∧ I.FG} :=
    ⟨pointIdeal A (Convexity.select z),point_maximal a _,point_finite H a _⟩
  apply Equiv.ofBijective e
  constructor
  · intro x y h
    have t := (same_ideal a (Convexity.select x) (Convexity.select y)).mp
      (congrArg Subtype.val h)
    simpa only [Convexity.point_select] using t
  rintro ⟨I,m,k⟩
  obtain ⟨x,rfl⟩ := (geometric H a I m).mp k
  exact ⟨Convexity.point A x,Subtype.ext ((same_ideal a _ _).mpr (Convexity.point_select _))⟩

theorem nongeometric (h : ¬ CompactSpace X) :
    ∃ M : Ideal A.Global, M.IsMaximal ∧ ¬ M.FG ∧ locus M = ∅ := by
  obtain ⟨I,i,_,k⟩ := free_ideal H a h
  obtain ⟨M,m,l⟩ := Ideal.exists_le_maximal I i
  have e : ¬(locus M).Nonempty := by
    rintro ⟨x,hx⟩
    have t : x ∈ locus I := fun f hf => hx f (l hf)
    rw [k] at t
    exact t
  exact ⟨M,m,fun fg => e (finitely_generated_zero H a M fg m.ne_top),
    Set.eq_empty_iff_forall_notMem.mpr fun x hx => e ⟨x,hx⟩⟩

theorem maximal_iff :
    (∀ M : Ideal A.Global, M.IsMaximal → M.FG) ↔ CompactSpace X := by
  constructor
  · intro k
    by_contra h
    obtain ⟨M,m,e,_⟩ := nongeometric H a h
    exact e (k M m)
  exact fun h I _ => (compact_ideal H a I).1
end Oka.Grauert.GlobalZeros
