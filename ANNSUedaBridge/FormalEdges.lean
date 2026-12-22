module

public import ANNSUedaBridge.FormalWindows

/-! # ANNS IV.6.15, arbitrary dimension. Realization of the logarithmic cocycle on the sublevel -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

variable {I K : Type} {J : DefiningIdeal L.object}

namespace Transition
variable {P : Transition L I}

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
variable {F : Completed P J} {S : Normalization (F.frame 0) K} {W : Opens X}

namespace Window
variable (S : Normalization (F.frame 0) K) (n : ℕ) (W : Opens X)

abbrev patches : Window S n W → Opens W := B
abbrev part {m : ℕ} (t : Fin (m+1) → Window S n W) : Opens W :=
  meet (X:=TopCat.of W) (patches S n W) t

def edges : OrderedCech.Comparison.A (O (surface L W)) (patches S n W) 1 := fun t =>
  fromFunction (f:=S.edge (t 0).idx (t 1).idx) (T:=part S n W t) fun p =>
    S.regular _ _ ((t 0).sub p.val (p.property 0)) ((t 1).sub p.val (p.property 1))

theorem value (t : Fin 2 → Window S n W) (p : part S n W t) :
    (surface L W).value (U:=part S n W t) p (edges S n W t) =
      S.edge (t 0).idx (t 1).idx p.val.val :=
  fromFunction_pt (f:=S.edge (t 0).idx (t 1).idx) (T:=part S n W t) (fun q =>
    S.regular _ _ ((t 0).sub q.val (q.property 0)) ((t 1).sub q.val (q.property 1))) p

theorem cocycle : d (O (surface L W)) (patches S n W) 1 (edges S n W) = 0 := by
  funext t
  apply pt_ext (V:=part S n W t) (L:=L)
  intro p
  change (surface L W).value p (d _ _ 1 (edges S n W) t) = pt L p 0
  rw [map_zero,next_pt,value,value,value,sub_add_eq_add_sub,add_comm,sub_eq_zero]
  exact S.relation (t 0).idx (t 1).idx (t 2).idx
    ((t 0).sub p.val (p.property 0)) ((t 1).sub p.val (p.property 1)) ((t 2).sub p.val (p.property 2))

def b0 (i : Window S n W) : Sec L i.B :=
  -fromFunction (T:=i.B) (f:=i.c) fun p => i.hol p.val p.property

def correction : OrderedCech.Comparison.A (O (surface L W)) (patches S n W) 0 :=
  liftZero (R:=surface L W) (B:=patches S n W) (b0 S n W)

theorem vertex_value (i : Window S n W) (p : i.B) :
    pt L p (vertex (correction S n W) i) = -i.c p.val.val := by
  rw [correction,vertex_lift,b0,map_neg,fromFunction_pt]

end Window
end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
