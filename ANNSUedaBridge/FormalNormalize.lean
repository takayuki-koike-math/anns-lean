module

public import ANNSUedaBridge.FormalSmallLog
public import ANNSUedaBridge.PairShrink

/-! # ANNS IV.6.15, arbitrary dimension. A single normalization on a neighborhood of the entire support -/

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

variable {a : Frame P J n}

open Lift

def Lift.res {i : I} (s : Lift a i) (U : Opens X) (k : U ≤ s.V) : Lift a i where
  V := U
  le := k.trans s.le
  f := s.f
  hol _ h := s.hol _ (k h)
  ne _ h := s.ne _ (k h)
  represents _ hx h := s.represents _ hx (k h)

structure Normalization (a : Frame P J n) (K : Type) where
  idx : K → I
  rep : ∀ i,Lift a (idx i)
  cover : ∀ x ∈ J.support,∃ i,x ∈ (rep i).V
  small : ∀ i j x,x ∈ (rep i).V → x ∈ (rep j).V → Lift.small ((rep i).ratio (rep j) x)

/-- Choose this neighborhood before invoking Rossi. -/
theorem normalize [T2Space X] (a : Frame P J n) (c : IsCompact J.support) (h : P.Covers J.support) :
    ∃ K : Type,∃ _ : Finite K,Nonempty (Normalization a K) := by
  obtain ⟨K,k,i,t,b⟩ := a.finite c h
  obtain ⟨U,u,v,w⟩ := shrink_pairs (X:=X) c (fun l => (t l).V) b
    (fun j k x => small ((t j).ratio (t k) x)) (fun j k x hx hj hk =>
      near_one ((t j).ratio_good (t k) hj hk) ((t j).ratio_one (t k) hx hj hk))
  exact ⟨K,k,⟨⟨i,fun l => (t l).res (U l) (v l),u,w⟩⟩⟩

namespace Normalization
variable (S : Normalization a K)

abbrev region : Opens X := iSup fun i => (S.rep i).V
theorem contains : J.support ⊆ (S.region : Set X) :=
  fun x hx => Opens.mem_iSup.mpr (S.cover x hx)

def edge (i j : K) : X → ℂ := (S.rep i).logarithm (S.rep j)

theorem regular (i j : K) (hi : x ∈ (S.rep i).V) (hj : x ∈ (S.rep j).V) :
    L.Good (S.edge i j) x := (S.rep i).log_hol (S.rep j) hi hj (S.small i j x hi hj)

theorem relation (i j k : K) (hi : x ∈ (S.rep i).V)
    (hj : x ∈ (S.rep j).V) (hk : x ∈ (S.rep k).V) :
    S.edge i j x + S.edge j k x = S.edge i k x :=
  (S.rep i).log_law (S.rep j) (S.rep k) hi hj hk (S.small i j x hi hj) (S.small j k x hj hk)

end Normalization
end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
