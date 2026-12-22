module

public import ANNS.ChapterIII.KazamaShrink

/-! # ANNS III.2.200. The algebraic direct limit of the quotient spaces, over all positive radii -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology
open scoped UniformConvergence
variable {W : Opens ℂ} {r s : ℝ}

abbrev Radii := OrderDual {a : ℝ // 0 < a}

def index (hr : 0 < r) : Radii := OrderDual.toDual ⟨r,hr⟩
def size (i : Radii) : ℝ := (OrderDual.ofDual i).val
theorem size_pos (i : Radii) : 0 < size i := (OrderDual.ofDual i).property
theorem size_mono {i j : Radii} (h : i ≤ j) : size j ≤ size i := h

local instance : Nonempty Radii := ⟨index zero_lt_one⟩

variable (hu : ‖u‖ = 1) (b : Bool)

abbrev stage (i : Radii) := Coker (stable_disc hu b (size i))

def transition (i j : Radii) (k : i ≤ j) : stage hu b i →ₗ[ℂ] stage hu b j :=
  (res _ _ (narrow b (size_mono k))).toLinearMap

instance directed : DirectedSystem (stage hu b) (fun i j k => ⇑(transition hu b i j k)) where
  map_self _ x := res_self _ x
  map_map _ _ _ _ _ x := res_comp _ _ _ _ _ x

abbrev Limit := Module.DirectLimit (stage hu b) (transition hu b)

def leg (i : Radii) : stage hu b i →ₗ[ℂ] Limit hu b :=
  Module.DirectLimit.of ℂ Radii (stage hu b) (transition hu b) i

theorem leg_res (i j : Radii) (k : i ≤ j) (x : stage hu b i) :
    leg hu b j (transition hu b i j k x) = leg hu b i x := Module.DirectLimit.of_f

def scalarAt (i : Radii) : ℂ →ₗ[ℂ] stage hu b i :=
  (constClass (stable_disc hu b (size i))).toLinearMap

theorem transition_const (i j : Radii) (k : i ≤ j) (c : ℂ) :
    transition hu b i j k (scalarAt hu b i c) = scalarAt hu b j c :=
  res_const _ _ (narrow b (size_mono k)) c

def constantLeg : ℂ →ₗ[ℂ] Limit hu b :=
  (leg hu b (index zero_lt_one)).comp (scalarAt hu b (index zero_lt_one))

theorem leg_const (i : Radii) (c : ℂ) :
    leg hu b i (scalarAt hu b i c) = constantLeg hu b c := by
  let j := index (r:=1) zero_lt_one
  obtain ⟨k,hi,hj⟩ := exists_ge_ge i j
  change _ = leg hu b j (scalarAt hu b j c)
  rw [← leg_res hu b i k hi,← leg_res hu b j k hj,transition_const,transition_const]

theorem constant_injective : Injective (constantLeg hu b) := by
  intro c a h
  have e : constantLeg hu b (c-a) = 0 := by rw [map_sub,h,sub_self]
  obtain ⟨j,k,t⟩ := Module.DirectLimit.of.zero_exact
    (G:=stage hu b) (f:=transition hu b) (i:=index zero_lt_one)
    (x:=scalarAt hu b (index zero_lt_one) (c-a)) e
  rw [transition_const] at t
  apply sub_eq_zero.mp
  exact const_injective hu (size_pos j) b (t.trans (map_zero _).symm)

theorem constant_surjective (d : Bound u) : Surjective (constantLeg hu b) := by
  intro x
  obtain ⟨i,a,rfl⟩ := Module.DirectLimit.exists_of (G:=stage hu b) (f:=transition hu b) x
  obtain ⟨s,c,p,t,e⟩ := shrink_class hu d (size_pos i) a
  have j : i ≤ index p := t.le
  refine ⟨c,?_⟩
  change _ = leg hu b i a
  rw [← leg_res hu b i (index p) j]
  have v : transition hu b i (index p) j a = scalarAt hu b (index p) c := e
  rw [v,leg_const]

def limitIso (d : Bound u) : Limit hu b ≃ₗ[ℂ] ℂ :=
  (LinearEquiv.ofBijective (constantLeg hu b)
    ⟨constant_injective hu b,constant_surjective hu b d⟩).symm

end ANNS.ChapterIII.Kazama
