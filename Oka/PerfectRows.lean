module

public import Oka.RegularAlgebra
public import Oka.GrauertStep

/-! Finite free modules with coordinatewise reduction. Representatives over the original ring will be retained through all cuts. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open RingTheory.Sequence
variable {R : Type} [CommRing R] {I J K L : Type}

def Inside (P : Ideal R) (x : I → R) : Prop := ∀ i, x i ∈ P

namespace Inside

variable {P Q : Ideal R} {t : R} {x y : I → R}

theorem zero : Inside P (0 : I → R) := fun _ => P.zero_mem

theorem bottom : Inside (⊥ : Ideal R) x ↔ x = 0 :=
  ⟨fun h => funext fun i => h i,fun h => h.symm ▸ zero⟩

theorem mono (hx : Inside P x) (e : P ≤ Q) : Inside Q x :=
  fun i => e (hx i)

theorem add (hx : Inside P x) (hy : Inside P y) : Inside P (x + y) :=
  fun i => P.add_mem (hx i) (hy i)

theorem sub (hx : Inside P x) (hy : Inside P y) : Inside P (x - y) :=
  fun i => P.sub_mem (hx i) (hy i)

theorem neg (hx : Inside P x) : Inside P (-x) :=
  fun i => P.neg_mem (hx i)

theorem multiple (ht : t ∈ P) (x : I → R) : Inside P (t • x) :=
  fun i => P.mul_mem_right (x i) ht

theorem map [Finite I] (hx : Inside P x) (u : (I → R) →ₗ[R] (J → R)) :
    Inside P (u x) := by
  let _ := Fintype.ofFinite I
  have e : (∑ i, x i • Pi.single i (1 : R)) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  intro j
  rw [← e,map_sum,Finset.sum_apply]
  apply Ideal.sum_mem
  intro i _
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  exact P.mul_mem_right _ (hx i)

theorem split (hx : Inside (P ⊔ Ideal.span {t}) x) :
    ∃ y : I → R, Inside P (x - t • y) := by
  have h (i : I) : ∃ r : R, x i - t * r ∈ P := by
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (hx i)
    obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp hb
    exact ⟨s,by rw [← e,add_sub_cancel_right]; exact ha⟩
  choose y hy using h
  exact ⟨y,hy⟩

theorem principal (hx : Inside P (t • x))
    (h : ∀ r : R, t * r ∈ P → r ∈ P) : Inside P x :=
  fun i => h (x i) (hx i)

end Inside
end Oka.Grauert.Perfect
