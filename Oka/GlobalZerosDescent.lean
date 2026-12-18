module

public import Oka.GlobalZerosUniform
public import Oka.ConvexCompact

/-! Descent of the principal global Nullstellensatz across a surjective holomorphic map with full pullback of functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} (u : Map A B f) (q : SteinFactor.FullPull A B f)

def pullRing : B.Global →+* A.Global :=
  (ρ A.R (show (⊤ : Opens X) ≤ pre f ⊤ from fun _ _ => trivial)).comp (pull u.ringMap ⊤)

theorem pull_value (t : B.Global) (x : X) :
    A.val (pullRing u t) x = B.val t (f x) := SteinFactor.val_pull u t x

include q

theorem pull_bijective : Function.Bijective (pullRing u) := by
  constructor
  · intro a b h
    apply B.ext
    intro y
    obtain ⟨x,hx⟩ := q.onto y.val
    change B.val a y.val = B.val b y.val
    rw [← hx,← pull_value u,← pull_value u,h]
  intro s
  obtain ⟨t,ht⟩ := q.lift ⊤ (ρ A.R le_top s)
  refine ⟨t,A.ext fun y => ?_⟩
  change A.val (pullRing u t) y.val = A.val s y.val
  rw [pull_value]
  exact (ht ⟨y.val,trivial⟩).symm.trans (A.res _ _ _)

include u
theorem principal_descent : Principal (unthick A) ↔ Principal (unthick B) := by
  have j := (pull_bijective u q).1
  have l := (pull_bijective u q).2
  constructor
  · intro h a b k
    have hk (x : X) : A.val (pullRing u a) x = 0 → A.val (pullRing u b) x = 0 := by
      rw [pull_value,pull_value]
      exact k _
    obtain ⟨n,hn,t,ht⟩ := h _ _ hk
    obtain ⟨r,rfl⟩ := l t
    exact ⟨n,hn,r,j (by rw [map_pow,map_mul]; exact ht)⟩
  intro h a b k
  obtain ⟨r,rfl⟩ := l a
  obtain ⟨s,rfl⟩ := l b
  have hk (y : Y) : B.val r y = 0 → B.val s y = 0 := by
    obtain ⟨x,rfl⟩ := q.onto y
    rw [← pull_value u,← pull_value u]
    exact k _
  obtain ⟨n,hn,d⟩ := h r s hk
  exact ⟨n,hn,by rw [← map_pow]; exact map_dvd _ d⟩
end Oka.Grauert.GlobalZeros
