module

public import Oka.SteinFactorFull

/-! Finitely many module generators separate points on each fibre of a finite map. -/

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


variable [T1Space W] [NormalSpace W]

theorem distinguishes (C : Functions W) (h : FiniteOver k) (x y : pre k V)
    (e : k x = k y) (hn : x ≠ y) :
    ∃ (D : Opens Y) (_ : D ≤ V) (i : k x ∈ D) (l : k y ∈ D)
      (t : Coeff C.R (pre k D)), C.ev ⟨x.val,i⟩ t = 1 ∧ C.ev ⟨y.val,l⟩ t = 0 := by
  have hc : IsClosed (Fiber k (k x) \ {x.val}) := ((h.finite _).subset sdiff_subset).isClosed
  obtain ⟨U,L,oU,oL,i,l,d⟩ := normal_separation
    (isClosed_singleton (x := x.val)) hc (disjoint_singleton_left.mpr fun e => e.2 rfl)
  let P : Opens W := ⟨U,oU⟩
  let Q : Opens W := ⟨L,oL⟩
  have hx : x.val ∈ P := i rfl
  have hy : y.val ∈ Q := l ⟨e.symm,fun k => hn (Subtype.ext (Eq.symm k))⟩
  obtain ⟨D,hd,j⟩ := h.closed (k x) (P ⊔ Q) (by
    intro z
    by_cases hz : z.val = x.val
    · exact Or.inl (show z.val ∈ P by rw [hz]; exact hx)
    · exact Or.inr (l ⟨z.property,hz⟩))
  obtain ⟨s,hs,ht⟩ := one_side (U := P) (W := Q) C d 1
  let r := (pre_le k (show D ⊓ V ≤ D from inf_le_left)).trans j
  have a : k x ∈ D ⊓ V := ⟨hd,x.property⟩
  have b : k y ∈ D ⊓ V := by rwa [← e]
  exact ⟨D ⊓ V,inf_le_right,a,b,ρ C.R r s,
    (C.res r ⟨x.val,a⟩ s).trans ((hs ⟨x.val,hx⟩).trans (map_one _)),
    (C.res r ⟨y.val,b⟩ s).trans (ht ⟨y.val,hy⟩)⟩

theorem Generates.separates {s : I → Coeff C.R (pre k V)}
    (hs : Generates C B k V s) (h : FiniteOver k) (x y : pre k V)
    (e : k x = k y) (he : ∀ i, C.ev x (s i) = C.ev y (s i)) : x = y := by
  by_contra hn
  obtain ⟨D,j,a,b,t,ht,hu⟩ := distinguishes C h x y e hn
  obtain ⟨L,i,hl,u,hw⟩ := hs D j t _ a
  have hy : k y ∈ L := by rwa [← e]
  have eq := (hw ⟨x.val,hl⟩).trans (Eq.trans
    (Finset.sum_congr rfl (fun r _ => congrArg₂ (· * ·)
      (congrArg (fun z : L => B.ev z (u r)) (Subtype.ext e)) (he r)))
    (hw ⟨y.val,hy⟩).symm)
  exact one_ne_zero (ht.symm.trans (eq.trans hu))
end Oka.Grauert.SteinFactor
