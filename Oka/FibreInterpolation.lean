module

public import Oka.SteinIntersections
public import Oka.ReductionCoherence
public import Oka.PushSections

/-! Interpolation on arbitrary finite subsets of one fibre from separation on saturated neighbourhoods. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Fibres
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Stein.Thickening AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {U V : Opens Y}
variable {I K : Type} {z : I → X}


def atFibre (hp : p ∈ U) (x : Fiber f p) : pre f U :=
  ⟨x.val,show f x.val ∈ U from by rw [x.property]; exact hp⟩

/-- The separating functions are allowed to live on varying preimages
of neighbourhoods of the base point. -/
def Separates (A : Functions X) (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) : Prop :=
  ∀ x y : Fiber f p, x ≠ y → ∃ (V : Opens Y) (hv : p ∈ V) (s : Coeff A.R (pre f V)),
    A.ev (atFibre hv x) s = 1 ∧ A.ev (atFibre hv y) s = 0

theorem Separates.delta (h : Separates A f p) (z : I → Fiber f p)
    (hi : Function.Injective z) (i : I) (t : Finset I) :
    ∃ (V : Opens Y) (hv : p ∈ V) (s : Coeff A.R (pre f V)),
      A.ev (atFibre hv (z i)) s = 1 ∧
      ∀ j ∈ t, j ≠ i → A.ev (atFibre hv (z j)) s = 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨⊤,trivial,1,map_one _,by simp⟩
  | @insert k t _ ih =>
    obtain ⟨V,hv,a,ha,hb⟩ := ih
    by_cases hk : k = i
    · subst k
      exact ⟨V,hv,a,ha,fun j hj hj' => hb j ((Finset.mem_insert.mp hj).resolve_left hj') hj'⟩
    obtain ⟨W,hw,b,hc,hd⟩ := h (z i) (z k) (hi.ne (Ne.symm hk))
    let u : V ⊓ W ≤ V := inf_le_left
    let v : V ⊓ W ≤ W := inf_le_right
    refine ⟨V ⊓ W,⟨hv,hw⟩,ρ A.R (pre_le f u) a * ρ A.R (pre_le f v) b,?_,?_⟩
    · rw [map_mul,A.res,A.res]
      exact (congrArg₂ (· * ·) ha hc).trans (one_mul _)
    · intro j hj hj'
      rw [map_mul,A.res,A.res]
      apply mul_eq_zero.mpr
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Or.inr hd
      · exact Or.inl (hb _ hj hj')

theorem Separates.basis [Fintype I] (h : Separates A f p) (z : I → Fiber f p)
    (hi : Function.Injective z) (i : I) :
    ∃ (V : Opens Y) (hv : p ∈ V) (s : Coeff A.R (pre f V)),
      ∀ j, A.ev (atFibre hv (z j)) s = if j = i then 1 else 0 := by
  obtain ⟨V,hv,s,hs,he⟩ := h.delta z hi i Finset.univ
  refine ⟨V,hv,s,fun j => ?_⟩
  by_cases hj : j = i
  · rw [hj,ite_eq_left rfl,hs]
  · rw [ite_eq_right hj]
    exact he _ (Finset.mem_univ _) hj

end Oka.Grauert.Fibres
