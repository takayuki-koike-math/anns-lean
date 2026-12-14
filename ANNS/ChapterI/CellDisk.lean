module

public import ANNS.ChapterI.CellCircle
public import ANNS.ChapterI.CellRose

/-! # Attaching a single two-cell kills exactly its boundary word
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


variable {X G : Type*} [TopologicalSpace X] [Group G]

open Cylinder Cylinder.Space

def apex : C(Circle,Unit) := ContinuousMap.const _ ()

abbrev Filled {o : X} (p : Path o o) := Space (attaching p) apex

variable {o : X} {p : Path o o} {u v : (I → Filled p) → G}

def includeBase (p : Path o o) : C(X,Filled p) := ⟨base,continuous_base⟩

theorem filled_connected [PathConnectedSpace X] (p : Path o o) : PathConnectedSpace (Filled p) :=
  Cylinder.connected _ (g := apex) fun _ ↦ ⟨1,Subsingleton.elim _ _⟩

theorem border (hu : FlatOn univ u) (q : I → Circle) (hq : Continuous q) :
    u (base ∘ (attaching p ∘ q)) * u (ray (attaching p) apex (q 1)) =
    u (ray (attaching p) apex (q 0)) := by
  have h := hu.square (fun z ↦ ray (attaching p) apex (q z.1) z.2)
    (continuous_bar.comp ((hq.comp continuous_fst).prodMk continuous_snd))
    (fun _ ↦ trivial)
  simp only [ray_zero,ray_one,apex,ContinuousMap.const_apply,hu.const _ (mem_univ _),mul_one] at h
  exact h

theorem kills (hu : FlatOn univ u) : u (base ∘ p) = 1 := by
  have e := border hu once once.continuous
  rw [attaching_once,show once 0 = 1 from (integerLoop 1).source,
    show once 1 = 1 from (integerLoop 1).target] at e
  exact mul_right_cancel (e.trans (one_mul _).symm)

theorem extend_disk (p : Path o o) {w : (I → X) → G} (hw : FlatOn univ w)
    (he : w p = 1) : ∃ u : (I → Filled p) → G, FlatOn univ u ∧
      ∀ q : I → X,Continuous q → u (base ∘ q) = w q := by
  obtain ⟨k,_,hk⟩ := trivial_on_boundary p hw he
  obtain ⟨u,hu,h,_⟩ := Cylinder.extend (attaching p) apex k hw hk
  exact ⟨u,hu,h⟩

theorem compare_disk (hu : FlatOn univ u) (hv : FlatOn univ v)
    {l : X → G} (hl : Related (fun q ↦ u (base ∘ q)) (fun q ↦ v (base ∘ q)) l) :
    ∃ d,Related u v d ∧ ∀ x,d (base x) = l x := by
  let R := fun a ↦ ray (attaching p) apex a
  let r : Unit → G := fun _ ↦ (u (R 1))⁻¹ * l (attaching p 1) * v (R 1)
  apply Cylinder.compare hu hv hl (r := r)
  intro a
  let q := PathConnectedSpace.somePath (1 : Circle) a
  have h := border hu q q.continuous
  have k := border hv q q.continuous
  have j := hl (attaching p ∘ q) ((attaching p).continuous.comp q.continuous)
  simp only [comp_apply,Path.source,Path.target] at h k j
  change u (R a) * ((u (R 1))⁻¹ * l (attaching p 1) * v (R 1)) =
    l (attaching p a) * v (R a)
  apply mul_left_cancel (a := u (base ∘ (attaching p ∘ q)))
  rw [← mul_assoc,h,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,← mul_assoc,j,
    mul_assoc,k]

end ANNS.AlgebraicTopology.Cell
