module

public import Oka.FibreDimensionStrata
public import Oka.RemmertSupport

/-! For proper maps, fibre dimension thresholds are analytic on the base. These thresholds measure all points of the fibre, not just a chosen branch. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

def jump (f : X ⟶ Y) (d : ℕ) : Set Y := f.base '' stratum f d

theorem jump_analytic (h : IsProperMap f.base) (d : ℕ) : AnalyticSubset Y.A (jump f d) :=
  remmert f.hol X.atlas Y.atlas h (analytic f d)

theorem jump_zero (f : X ⟶ Y) : jump f 0 = Set.range f.base := by
  refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
  rintro y ⟨x,rfl⟩
  refine ⟨x,?_,rfl⟩
  obtain ⟨n,t⟩ := finite f x
  change ((0 : ℕ) : _) ≤ dimension f x
  rw [t,Nat.cast_le]
  exact Nat.zero_le _

theorem not_jump (f : X ⟶ Y) (y : Y) (d : ℕ) :
    y ∉ jump f (d+1) ↔ AnalyticDimension.Bounded X.A (Fiber f.base y) d := by
  constructor
  · intro h x t
    obtain rfl : f.base x = y := t
    exact le_of_not_gt fun k => h ⟨x,(threshold f x d).mpr k,rfl⟩
  rintro h ⟨x,t,rfl⟩
  exact ((threshold f x d).mp t).not_ge (h x rfl)

theorem open_bound (h : IsProperMap f.base) (d : ℕ) :
    IsOpen {y | AnalyticDimension.Bounded X.A (Fiber f.base y) d} := by
  rw [show {y | AnalyticDimension.Bounded X.A (Fiber f.base y) d} = (jump f (d+1))ᶜ from
    Set.ext fun y => (not_jump f y d).symm]
  exact (jump_analytic h _).closed.isOpen_compl

theorem on_compact (f : X ⟶ Y) {K : Set X} (h : IsCompact K) :
    ∃ d : ℕ, ∀ x ∈ K, dimension f x ≤ d := by
  let V (n : ℕ) := {z | n < dimension f z}ᶜ
  have c : K ⊆ ⋃ n, V n := by
    intro x _
    obtain ⟨n,e⟩ := finite f x
    exact mem_iUnion.mpr ⟨n,not_lt.mpr e.le⟩
  obtain ⟨t,k⟩ := h.elim_finite_subcover V (fun n => (above f n).closed.isOpen_compl) c
  refine ⟨t.sup id,fun x hx => ?_⟩
  obtain ⟨n,u,v⟩ := mem_iUnion₂.mp (k hx)
  exact (le_of_not_gt v).trans (Nat.cast_le.mpr (Finset.le_sup (f := id) u))

theorem bounded_near (h : IsProperMap f.base) (y : Y) :
    ∃ d : ℕ, ∀ᶠ z in 𝓝 y, AnalyticDimension.Bounded X.A (Fiber f.base z) d := by
  obtain ⟨d,t⟩ := on_compact f (h.isCompact_preimage (isCompact_singleton (x := y)))
  refine ⟨d,(open_bound h d).eventually_mem (x := y) ?_⟩
  exact (not_jump f y d).mp (by rintro ⟨x,hx,rfl⟩; exact ((threshold f x d).mp hx).not_ge (t x rfl))
end Oka.Grauert.AnalyticSpace.FibreDimension
