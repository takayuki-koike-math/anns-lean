module

public import ANNS.ChapterI.MonoFrame

/-! # Path frames on simply connected open neighborhoods
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Flat

open AlgebraicTopology Path.Homotopic.Quotient
open scoped unitInterval
variable {X ι : Type*} [TopologicalSpace X] {b x y z : X}

theorem map_trans {Y : Type*} [TopologicalSpace Y] (p : Paths x y) (q : Paths y z)
    (f : C(X,Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  exact congrArg Path.Homotopic.Quotient.mk (p.map_trans q f.continuous)

theorem liftable {U : Set X} {x y : U} (γ : Path (x : X) y) (h : ∀ t,γ t ∈ U) :
    ∃ p : Paths x y, p.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X)) =
      Path.Homotopic.Quotient.mk γ := by
  let δ : Path x y := {
    toFun t := ⟨γ t,h t⟩
    continuous_toFun := γ.continuous.subtype_mk _
    source' := Subtype.ext γ.source
    target' := Subtype.ext γ.target }
  exact ⟨Path.Homotopic.Quotient.mk δ,rfl⟩

theorem paths_in_chart [PathConnectedSpace X] (b : X) {U : Set X} (hU : IsSimplyConnected U) :
    ∃ s : ∀ x, Paths b x, (b ∈ U → s b = Path.Homotopic.Quotient.refl b) ∧
    ∀ x y (γ : Path x y), (∀ t, γ t ∈ U) → (s x).trans (Path.Homotopic.Quotient.mk γ) = s y := by
  classical
  let : SimplyConnectedSpace U := hU
  let u : U := Classical.arbitrary U
  let inc : C(U,X) := ⟨Subtype.val,continuous_subtypeVal⟩
  let q (x : U) : Paths u x := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath u x)
  let p : Paths b u.val := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)
  let s (x : X) : Paths b x := if h : x ∈ U then p.trans ((q ⟨x,h⟩).map inc) else
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)
  refine ⟨fun x ↦ (s b).symm.trans (s x),fun _ ↦ symm_trans _,?_⟩
  intro x y γ h
  have hx : x ∈ U := γ.source ▸ h 0
  have hy : y ∈ U := γ.target ▸ h 1
  obtain ⟨δ,hδ⟩ := liftable (x := (⟨x,hx⟩ : U)) (y := ⟨y,hy⟩) γ h
  have hq : (q ⟨x,hx⟩).trans δ = q ⟨y,hy⟩ := Subsingleton.elim _ _
  have hs : (s x).trans (Path.Homotopic.Quotient.mk γ) = s y := by
    unfold s
    rw [dite_eq_left hx,dite_eq_left hy,trans_assoc,← hδ,← map_trans,hq]
  rw [trans_assoc,hs]

/-- One simply connected open neighborhood per point suffices. -/
def SimpleNeighborhoods (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U

def localPaths [PathConnectedSpace X] (b : X) (h : SimpleNeighborhoods X) : PathAtlas b X where
  U i := (h i).choose
  opened i := (h i).choose_spec.1
  cover x := ⟨x,(h x).choose_spec.2.1⟩
  s i := (paths_in_chart b (h i).choose_spec.2.2).choose
  start i := (paths_in_chart b (h i).choose_spec.2.2).choose_spec.1
  extend i := (paths_in_chart b (h i).choose_spec.2.2).choose_spec.2 _ _

end ANNS.CousinData.Flat
