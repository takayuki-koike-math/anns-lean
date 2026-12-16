module

public import Oka.SteinFactorTopology

/-! Over a finite map one may extend sections near a single sheet to all sheets after shrinking the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]
variable {j : TopCat.of X ⟶ TopCat.of W} {k : TopCat.of W ⟶ TopCat.of Y}
variable {P Q : Opens W} {w : W}


theorem local_extension [T1Space W] [NormalSpace W]
    (h : FiniteOver k) (hw : k w ∈ V) (hp : w ∈ P) (s : Coeff A.R (pre j P)) :
    ∃ (D : Opens Y) (_ : D ≤ V) (_ : k w ∈ D) (Q : Opens W) (_ : w ∈ Q)
      (_ : Q ≤ P) (t : Coeff A.R (pre (j ≫ k) D)),
        ∀ x : pre (j ≫ k) D, ∀ _hx : j x ∈ Q, ∀ h' : j x ∈ P,
          A.ev x t = A.ev ⟨x.val,h'⟩ s := by
  have hc : IsClosed (Fiber k (k w) \ {w}) :=
    ((h.finite _).subset sdiff_subset).isClosed
  obtain ⟨U,L,oU,oL,i,l,d⟩ := normal_separation
    (isClosed_singleton (x := w)) hc (disjoint_singleton_left.mpr fun e => e.2 rfl)
  let Q := (⟨U,oU⟩ : Opens W) ⊓ P
  let H : Opens W := ⟨L,oL⟩
  have hq : w ∈ Q := ⟨i rfl,hp⟩
  obtain ⟨D,hd,he⟩ := h.closed (k w) (Q ⊔ H) (by
    intro z
    by_cases hz : z.val = w
    · exact Or.inl (show z.val ∈ Q by rw [hz]; exact hq)
    · exact Or.inr (l ⟨z.property,hz⟩))
  have di : Disjoint (pre j Q : Set X) (pre j H : Set X) :=
    disjoint_left.mpr fun _ x y => disjoint_left.mp d x.1 y
  let i : Q ≤ P := inf_le_right
  obtain ⟨t,ht,_⟩ := one_side A di (ρ A.R (pre_le j i) s)
  let r : pre (j ≫ k) (D ⊓ V) ≤ pre j Q ⊔ pre j H := fun _ e => he e.1
  refine ⟨D ⊓ V,inf_le_right,⟨hd,hw⟩,Q,hq,i,ρ A.R r t,fun x hx _ => ?_⟩
  let y : pre j Q := ⟨x.val,hx⟩
  exact (A.res r x t).trans ((ht y).trans (A.res (pre_le j i) y s))
end Oka.Grauert.SteinFactor
