module

public import ANNS.ChapterI.CellUniqueness

/-! # Free loops of the one-vertex graph, including the empty family
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


namespace Cylinder

variable {A X D Y G : Type*} [TopologicalSpace A] [TopologicalSpace X]
  [TopologicalSpace D] [TopologicalSpace Y] [Group G] {f : C(A,X)} {g : C(A,D)}

open Space

theorem connected [PathConnectedSpace X] (f : C(A,X)) {g : C(A,D)}
    (hg : Surjective g) : PathConnectedSpace (Space f g) := by
  let x := Classical.arbitrary X
  have H (y : X) : Joined (base x : Space f g) (base y) :=
    (PathConnectedSpace.joined x y).map continuous_base
  have E (z : Space f g) : Joined (base x) z := by
    cases z with
    | base y => exact H y
    | tip d =>
      obtain ⟨a,rfl⟩ := hg d
      exact (H (f a)).trans ⟨edge f g a⟩
    | band a t ht kt =>
      rw [← ray_band a t ht kt]
      apply (H (f a)).trans
      rw [← ray_zero (f := f) (g := g) a]
      exact ⟨⟨⟨seg (ray f g a) 0 t,continuous_seg (continuous_ray a) _ _⟩,seg_zero (ray f g a) 0 t,seg_one (ray f g a) 0 t⟩⟩
  exact ⟨⟨base x⟩,fun y z ↦ (E y).symm.trans (E z)⟩

end Cylinder

namespace Rose
open Cylinder Cylinder.Space
variable {E G : Type*} [TopologicalSpace E] [DiscreteTopology E] [Group G]

def start (E : Type*) [TopologicalSpace E] : C(E × Bool,Unit) := ContinuousMap.const _ ()
def finish (E : Type*) [TopologicalSpace E] : C(E × Bool,E) := ⟨Prod.fst,continuous_fst⟩

abbrev Graph (E : Type*) [TopologicalSpace E] := Space (start E) (finish E)
def root (E : Type*) [TopologicalSpace E] : Graph E := base ()
def arc (e : E) (b : Bool) : Path (root E) (tip e) := edge (start E) (finish E) (e,b)
def loop (e : E) : Path (root E) (root E) := (arc e false).trans (arc e true).symm

theorem joined (E : Type*) [TopologicalSpace E] : PathConnectedSpace (Graph E) :=
  connected (start E) (g := finish E) (fun e ↦ ⟨(e,false),rfl⟩)

theorem realise (k : E → G) : ∃ w : (I → Graph E) → G,
    FlatOn univ w ∧ ∀ i,w (loop i) = k i := by
  cases isEmpty_or_nonempty E with
  | inl h => exact ⟨fun _ ↦ 1,⟨fun _ _ ↦ rfl,fun _ _ _ ↦ rfl⟩,fun e ↦ isEmptyElim e⟩
  | inr h =>
    let K := fun a : E × Bool ↦ if a.2 then (1 : G) else k a.1
    have hw : FlatOn (univ : Set Unit) (fun _ ↦ (1 : G)) :=
      ⟨fun _ _ ↦ rfl,fun _ _ _ ↦ rfl⟩
    obtain ⟨w,h,_,he⟩ := Cylinder.extend (start E) (finish E) K hw
      (fun p hp ↦ by rw [one_mul,hp.isConst_of_preconnectedSpace 1 0])
    refine ⟨w,h,fun e ↦ ?_⟩
    rw [loop,h.trans,h.symm]
    change w (ray _ _ (e,false)) * (w (ray _ _ (e,true)))⁻¹ = _
    simp [he,K]

theorem compare_loops {w v : (I → Graph E) → G} (hw : FlatOn univ w)
    (hv : FlatOn univ v) (he : ∀ i,w (loop i) = v (loop i)) :
    ∃ d,Related w v d ∧ d (root E) = 1 := by
  cases isEmpty_or_nonempty E with
  | inl h =>
    have hx : ∀ z : Graph E,z = root E := by
      intro z
      cases z with
      | base x => cases x; rfl
      | tip e => exact isEmptyElim e
      | band a => exact isEmptyElim a.1
    refine ⟨fun _ ↦ 1,?_,rfl⟩
    intro p _
    rw [show p = (fun _ ↦ root E) from funext fun _ ↦ hx _,hw.const _ trivial,hv.const _ trivial]
  | inr h =>
    let r := fun e ↦ (w (arc e true))⁻¹ * v (arc e true)
    obtain ⟨d,hd,hd'⟩ := Cylinder.compare hw hv (l := fun _ ↦ 1) (r := r)
      (by
        intro p _
        have e : (base ∘ p : I → Graph E) = fun _ ↦ root E := funext fun t ↦ by
          change base (p t) = base ()
          rw [Subsingleton.elim (p t) ()]
        dsimp only
        rw [e,hw.const _ trivial,hv.const _ trivial])
      (by
        rintro ⟨e,b⟩
        change w (arc e b) * ((w (arc e true))⁻¹ * v (arc e true)) = 1 * v (arc e b)
        rw [one_mul,← mul_assoc]
        cases b
        · have hh := he e
          rw [loop,hw.trans,hv.trans,hw.symm,hv.symm] at hh
          rw [hh,inv_mul_cancel_right]
        · rw [mul_inv_cancel,one_mul])
    exact ⟨d,hd,hd' ()⟩

end Rose

end ANNS.AlgebraicTopology.Cell
