module

public import Oka.ConvexProjection

/-! The fibres of local reductions coincide with the global equivalence classes close to each compact hull. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

def select (z : Space A) : X := ((quotient A).surjective z).choose
theorem point_select (z : Space A) : point A (select z) = z := ((quotient A).surjective z).choose_spec

theorem Model.to_point (M : Model A U) {x y : U} (e : M.j x = M.j y) :
    point A x.val = point A y.val := by
  apply (same A _ _).mpr
  intro t
  obtain ⟨s,hs⟩ := M.lifts_global t
  rw [hs,hs,e]

variable [LocallyCompactSpace X] (H : Convex A)

def inner (U : Opens X) : Opens (Space A) :=
  ⟨(point A '' (U : Set X)ᶜ)ᶜ,(closed H _ U.isOpen.isClosed_compl).isOpen_compl⟩

theorem mem_inner {z : Space A} : z ∈ inner H U ↔ ∀ x : X, point A x = z → x ∈ U := by
  refine ⟨fun h y e => Classical.byContradiction fun k => h ⟨y,k,e⟩,?_⟩
  rintro h ⟨y,hy,e⟩
  exact hy (h y e)

theorem inner_le : pre (π A) (inner H U) ≤ U :=
  fun y h => (mem_inner H).mp h y rfl

variable [T2Space X] [SecondCountableTopology X] (a : Atlas A)
include H a

theorem Model.eq_iff (M : Model A U) (x y : U) (hx : point A x.val ∈ inner H U) :
    M.j x = M.j y ↔ point A x.val = point A y.val := by
  refine ⟨M.to_point,fun e => ?_⟩
  by_contra hn
  obtain ⟨s,d⟩ := M.stein.separate _ _ hn
  have i : A.hull {x.val} ⊆ U := by
    rw [hull_singleton a]
    exact (mem_inner H).mp hx
  have k := local_equality a H isCompact_singleton i rfl ((same _ _ _).mp e) (M.hol_global s)
  exact d ((M.extend_val _ x).symm.trans (k.trans (M.extend_val _ y)))

theorem connected (z : Space A) : IsConnected (Fiber (π A) z) := by
  obtain ⟨x,rfl⟩ := (quotient A).surjective z
  obtain ⟨U,i,⟨M⟩⟩ := local_model a H (H {x} isCompact_singleton)
  have hx : point A x ∈ inner H U :=
    (mem_inner H).mpr (by rw [hull_singleton a] at i; exact i)
  let u : U := ⟨x,(mem_inner H).mp hx _ rfl⟩
  have e : Fiber (π A) (point A x) = Subtype.val '' Fiber M.j (M.j u) := by
    ext y
    constructor
    · intro h
      let v : U := ⟨y,(mem_inner H).mp hx _ h⟩
      exact ⟨v,((M.eq_iff H a u v hx).mpr (Eq.symm h)).symm,rfl⟩
    · rintro ⟨v,h,rfl⟩
      exact M.to_point (x := v) (y := u) h
  rw [e]
  exact (M.conn _).image _ continuous_subtypeVal.continuousOn
end Oka.Grauert.Convexity
