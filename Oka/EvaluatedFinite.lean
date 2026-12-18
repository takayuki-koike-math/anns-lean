module

public import Oka.EvaluatedFunctions
public import Oka.DisjointSections

/-! Over a finite closed map, extend arbitrary sections near one point of a fibre by zero at all other sheets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Evaluated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {x y : X}
variable {U W : Opens X} {V D : Opens Y}

variable [T2Space X]

theorem extend_zero (h : FiniteOver f) (hx : f x ∈ V) (hu : x ∈ U) (s : Coeff R U) :
    ∃ (D : Opens Y) (_ : D ≤ V) (_ : f x ∈ D) (t : Coeff R (pre f D)) (W : Opens X)
      (i : W ≤ U) (j : W ≤ pre f D), x ∈ W ∧ ρ R j t = ρ R i s ∧
        ∀ y, f y = f x → y ≠ x → ∃ (P : Opens X) (k : P ≤ pre f D), y ∈ P ∧ ρ R k t = 0 := by
  let z : Fiber f (f x) := ⟨x,rfl⟩
  let L (w : Fiber f (f x)) : Opens X := if w = z then U else ⊤
  have m (w : Fiber f (f x)) : w.val ∈ L w := by
    unfold L
    split
    · subst w; exact hu
    · trivial
  let G (w : Fiber f (f x)) : Opens X :=
    ⟨(Fiber f (f x) \ {w.val})ᶜ,(((h.finite _).subset sdiff_subset).isClosed).isOpen_compl⟩
  obtain ⟨D,l,d,A,a',j,c,r⟩ := h.shrink hx (fun w => L w ⊓ G w)
    (fun w => ⟨m w,fun t => t.2 rfl⟩)
  have a (w) : A w ≤ L w := (a' w).trans inf_le_left
  have i (w : Fiber f (f x)) : w.val ∈ A w := by
    obtain ⟨v,hv⟩ := c w.val (show f w.val ∈ D from w.property.symm ▸ d)
    have e : w = v := Subtype.ext (by
      by_contra ne
      exact (a' v hv).2 ⟨w.property,ne⟩)
    exact e.symm ▸ hv
  have u : A z ≤ U := (a z).trans (le_of_eq (ite_eq_left rfl))
  let b (w : Fiber f (f x)) : Coeff R (A w) :=
    if e : w = z then ρ R (show A w ≤ U from e.symm ▸ u) s else 0
  obtain ⟨t,v⟩ := Transfer.glue (SheafOfModules.unit R) j c r b
  refine ⟨D,l,d,t,A z,u,j z,i z,?_,?_⟩
  · exact (show ρ R (j z) t = b z from v z).trans (dite_eq_left rfl)
  intro y hy ne
  let w : Fiber f (f x) := ⟨y,hy⟩
  have e : w ≠ z := fun k => ne (congrArg Subtype.val k)
  exact ⟨A w,j w,i w,(show ρ R (j w) t = b w from v w).trans (dite_eq_right e)⟩

theorem separate (e : Evaluated R) (h : FiniteOver f)
    (hx : f x ∈ V) (hy : f y = f x) (ne : y ≠ x) :
    ∃ (D : Opens Y) (_ : D ≤ V) (u : f x ∈ D) (v : f y ∈ D)
      (s : Coeff R (pre f D)), e.ev (U := pre f D) ⟨x,u⟩ s = 1 ∧
        e.ev (U := pre f D) ⟨y,v⟩ s = 0 := by
  obtain ⟨D,l,d,s,W,i,j,a,r,m⟩ := extend_zero h hx
    (show x ∈ (⊤ : Opens X) from trivial) (1 : Coeff R ⊤)
  obtain ⟨P,k,b,t⟩ := m y hy ne
  refine ⟨D,l,d,hy.symm ▸ d,s,?_,?_⟩
  · rw [← e.res j ⟨x,a⟩,r,map_one,map_one]
  · rw [← e.res k ⟨y,b⟩,t,map_zero]
end Oka.Grauert.Evaluated
