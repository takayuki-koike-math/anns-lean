module

public import ANNS.ChapterIII.BumpFrechet
public import Oka.ConvexInterpolation

/-! # ANNS III.2.181. Runge pairs with finitely many exterior points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support
open Oka.Grauert.Convexity
variable {D : Set X} {u v w : X → ℂ} {a : Atlas A}

/-- Runge approximation with arbitrary precision at any finite list of
    points outside the old open set. The old function need not be bounded. -/
structure Approximates (A : Functions X) (U V : Opens X) : Prop where
  le : U ≤ V
  near : ∀ {u : X → ℂ}, Hol A U u → ∀ {K : Set X}, IsCompact K → K ⊆ U →
    ∀ {D : Set X}, D.Finite → D ⊆ V → Disjoint (U : Set X) D →
      ∀ (g : X → ℂ) {r : ℝ}, 0 < r → ∃ w : X → ℂ, Hol A V w ∧
        (∀ x ∈ K, ‖w x - u x‖ ≤ r) ∧ ∀ x ∈ D, ‖w x - g x‖ ≤ r

theorem Approximates.refl (A : Functions X) (U : Opens X) : Approximates A U U := by
  refine ⟨le_rfl,?_⟩
  intro u f K _ _ D _ h l g r p
  exact ⟨u,f,fun _ _ => by simp [p.le],fun _ i => (Set.disjoint_left.mp l (h i) i).elim⟩

theorem Approximates.shrink (h : Approximates A U W) (i : U ≤ V) (j : V ≤ W) :
    Approximates A U V := by
  refine ⟨i,?_⟩
  intro u f K k b D d l o g r p
  obtain ⟨s,z,y,t⟩ := h.near f k b d (l.trans j) o g p
  exact ⟨s,z.mono j,y,t⟩

theorem norm_step {a b c : ℂ} (p : ‖a - b‖ ≤ r / 2) (q : ‖b - c‖ ≤ r / 2) :
    ‖a - c‖ ≤ r :=
  (show ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ by simpa only [dist_eq_norm] using dist_triangle a b c).trans ((add_le_add p q).trans_eq (add_halves _))

theorem Approximates.trans (h : Approximates A U V) (i : Approximates A V W) :
    Approximates A U W := by
  refine ⟨h.le.trans i.le,?_⟩
  intro u f K k b D d l o g r p
  obtain ⟨s,z,y,t⟩ := h.near f k b (d.inter_of_left (V : Set X)) inter_subset_right
    (o.mono_right inter_subset_left) g (half_pos p)
  obtain ⟨w,m,a,c⟩ := i.near z (k.union (d.inter_of_left (V : Set X)).isCompact)
    (union_subset (b.trans h.le) inter_subset_right) (show (D \ (V : Set X)).Finite from d.sdiff)
    (sdiff_subset.trans l) (Set.disjoint_left.mpr fun _ hx hy => hy.2 hx) g (half_pos p)
  refine ⟨w,m,fun x hx => norm_step (a x (Or.inl hx)) (y x hx),fun x hx => ?_⟩
  by_cases j : x ∈ V
  · exact norm_step (a x (Or.inr ⟨hx,j⟩)) (t x ⟨hx,j⟩)
  exact (c x ⟨hx,j⟩).trans (half_le_self p.le)

end ANNS.ChapterIII.Bumping.Runge

