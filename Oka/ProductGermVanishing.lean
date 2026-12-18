module

public import Oka.ProductGermFiniteRelation

/-! Finite sums of products descend to every compatible pair of homomorphisms that kills the vertical ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProductGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm Cartesian
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable (a : Atlas A) (b : Atlas B) {x : X} {y : Y}
variable {I J : Type} {f : X → ℂ} {g : Y → ℂ} {H : X × Y → ℂ}

variable {C : Type} [CommRing C]
variable (α : baseStalk A x →+* C) (β : baseStalk B y →+* C)
variable (e : ∀ z : ℂ, α (scalar a x z) = β (scalar b y z))
variable (L : Ideal (baseStalk B y)) (k : L ≤ RingHom.ker β)
include e k

theorem vanish [Fintype I] (s : I → baseStalk A x) (t : I → baseStalk B y)
    (h : ∑ i, fst a b x y (s i) * snd a b x y (t i) ∈ L.map (snd a b x y)) :
    ∑ i, α (s i) * β (t i) = 0 := by
  choose F hF using fun i => represents (s i)
  refine finite_relation a α hF (fun i => β (t i)) ?_
  filter_upwards [relation a b L t hF h] with z hz
  have r := RingHom.mem_ker.mp (k hz)
  simpa only [map_sum,map_mul,e] using r

theorem vanish_finset (l : Finset I) (s : I → baseStalk A x) (t : I → baseStalk B y)
    (h : ∑ i ∈ l, fst a b x y (s i) * snd a b x y (t i) ∈ L.map (snd a b x y)) :
    ∑ i ∈ l, α (s i) * β (t i) = 0 := by
  rw [← Finset.sum_attach]
  rw [← Finset.sum_attach] at h
  exact vanish a b α β e L k (fun i : l => s i) (fun i : l => t i) h
end Oka.Grauert.ProductGerm
