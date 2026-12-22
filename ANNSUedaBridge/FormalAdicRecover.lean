module

public import ANNSUedaBridge.FormalAdicRead

/-! # ANNS IV.2.18. Local representatives after passing from intrinsic jets back to the analytic tower -/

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

namespace Recompletion

abbrev rad (J : DefiningIdeal R) := Intrinsic.ideal (object J)

def mark (J : DefiningIdeal R) (p : J.base) : (rad J).base :=
  ⟨p, (Intrinsic.support (object J)).ge trivial⟩

theorem continuous_mark (J : DefiningIdeal R) : Continuous (mark J) :=
  continuous_id.subtype_mk _

variable {W L : Opens J.base}

abbrev Twice (J : DefiningIdeal R) (W : Opens J.base) :=
  Model.Sec (rad J) ((rad J).pre W)

def atPoint (s : Twice J W) (q : W) : Fiber J q.val :=
  s.val ⟨mark J q.val,q.property⟩

variable (h : IsComplexSpace R) (hj : J.IsCoherent)
include h hj

theorem read_germ (u : Small J p m n) (hp : p ∈ L) (a : Model.Sec J L) {t : Fiber J p}
    (e : level _ m t = Tower.take _ m ((Model.presheaf J J.support).germ L p hp a)) :
    level _ n (flatten h hj p t) = level _ n (a.val ⟨p,hp⟩) := by
  refine (read_rep h hj u e.symm).trans ?_
  exact (reduction_formula _ n).trans (congrArg (level _ n) (Model.value_germ J p hp a))

/-- For a given point and a fixed degree n, only one intrinsic degree
is needed on a neighborhood. It may depend on the point and on n. -/
theorem regular (s : Twice J W) :
    Model.Regular J (U:=W) (fun q => flatten h hj q.val (atPoint s q)) := by
  intro q n
  obtain ⟨m,r⟩ := intrinsic_near h hj q.val n
  obtain ⟨D,b,u,w⟩ := s.property ⟨mark J q.val,q.property⟩ m
  let L : Opens J.base := D
  let a : Model.Sec J L := b
  have k : q.val ∈ L := u
  obtain ⟨B,t,d,v⟩ := a.property ⟨q.val,k⟩ n
  refine ⟨B,t,d,?_⟩
  have ne := (continuous_mark J).continuousAt (x:=q.val) |>.eventually w
  filter_upwards [ne,r,L.isOpen.mem_nhds k,v] with y hy e i f
  intro g j
  exact (read_germ h hj e i a (t:=atPoint s ⟨y,g⟩) (hy g i)).trans (f i j)

def recover (s : Twice J W) : Model.Sec J W :=
  ⟨fun q => flatten h hj q.val (atPoint s q), regular h hj s⟩

end Recompletion

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
