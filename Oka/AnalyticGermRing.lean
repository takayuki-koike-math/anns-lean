module

public import Oka.AnalyticGermValue
public import Oka.NormalizeRing
public import Oka.NormalizeIntegralClosure

/-! Pointwise arithmetic and scalar germs in a reduced analytic local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {x : X} {y : Y} {U V W : Opens X}
variable {f g : X → ℂ} {r s : stalk A.R x}
variable {j : TopCat.of X ⟶ TopCat.of Y} {I J : Type}

theorem rep_zero : Rep A (0 : stalk A.R x) 0 :=
  ⟨⊤,trivial,0,map_zero _,fun _ => map_zero _⟩

theorem rep_one : Rep A (1 : stalk A.R x) 1 :=
  ⟨⊤,trivial,1,map_one _,fun _ => map_one _⟩

/-- Scalar map at the point, determined uniquely by constant functions. -/
def scalar (a : Atlas A) (x : X) : ℂ →+* baseStalk A x :=
  (StalkRing.global A.R x).comp a.scalars

theorem rep_const (a : Atlas A) (z : ℂ) : Rep A (scalar a x z) (fun _ => z) :=
  ⟨⊤,trivial,a.scalars z,rfl,a.ev_scalars z⟩

theorem Rep.add (h : Rep A r f) (k : Rep A s g) : Rep A (r + s) (f + g) := by
  obtain ⟨U,hp,a,rfl,t⟩ := h
  obtain ⟨D,hq,b,rfl,l⟩ := k
  refine ⟨U ⊓ D,⟨hp,hq⟩,ρ A.R inf_le_left a + ρ A.R inf_le_right b,?_,fun y => ?_⟩
  · rw [map_add,StalkRing.restrict,StalkRing.restrict]
  rw [map_add,A.res,A.res,t,l]
  rfl

theorem Rep.sub (h : Rep A r f) (k : Rep A s g) : Rep A (r - s) (f - g) := by
  obtain ⟨U,hp,a,rfl,t⟩ := h
  obtain ⟨D,hq,b,rfl,l⟩ := k
  refine ⟨U ⊓ D,⟨hp,hq⟩,ρ A.R inf_le_left a - ρ A.R inf_le_right b,?_,fun y => ?_⟩
  · rw [map_sub,StalkRing.restrict,StalkRing.restrict]
  rw [map_sub,A.res,A.res,t,l]
  rfl

theorem Rep.mul (h : Rep A r f) (k : Rep A s g) : Rep A (r * s) (f * g) := by
  obtain ⟨U,hp,a,rfl,t⟩ := h
  obtain ⟨D,hq,b,rfl,l⟩ := k
  refine ⟨U ⊓ D,⟨hp,hq⟩,ρ A.R inf_le_left a * ρ A.R inf_le_right b,?_,fun y => ?_⟩
  · rw [map_mul,StalkRing.restrict,StalkRing.restrict]
  rw [map_mul,A.res,A.res,t,l]
  rfl

theorem rep_sum (t : Finset I) {a : I → stalk A.R x} {u : I → X → ℂ}
    (h : ∀ i ∈ t, Rep A (a i) (u i)) :
    Rep A (∑ i ∈ t, a i) (fun y => ∑ i ∈ t, u i y) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact rep_zero
  | @insert i t ht ih =>
    simp only [Finset.sum_insert ht]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Oka.Grauert.AnalyticGerm
