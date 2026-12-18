module

public import Oka.FibreDimensionFiniteImage

/-! Local jump estimates only use the source dimensions at points of the given fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

theorem local_jump_bound_at (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (l : ∀ x ∈ onSet f E q, f.base x = y → localDim X.A E x ≤ ((n+q : ℕ) : WithBot ℕ∞)) :
    localDim Y.A (jumpOn f E q) y ≤ n := by
  obtain ⟨K,c,r⟩ := exists_compact_mem_nhds y
  let G := {F ∈ components X.A E | (F ∩ (E ∩ f.base ⁻¹' K)).Nonempty}
  have g : G.Finite := AnalyticSets.on_compact X.atlas a (compact_over h c)
  let u := fun F => jumpOn f F q
  have t : ∀ Z ∈ u '' G, localDim Y.A Z y ≤ n := by
    rintro _ ⟨F,i,rfl⟩
    have e := i.1.1
    have p := proper_subset h e.1.closed e.2.2
    by_cases v : y ∈ u F
    · apply jumpOn_bound e.1 p _ y v
      obtain ⟨x,hx,z⟩ := v
      intro w hw
      rw [AnalyticDimension.pure X.atlas e.1 e.2.1 hw hx.1]
      exact (localDim_mono X.A (Eventually.of_forall fun _ h => e.2.2 h)).trans
        (l x (onSet_mono f e.2.2 q hx) z)
    have d := (jumpOn_analytic f e.1 p q).closed
    refine (localDim_mono Y.A (F := {y}) ?_).trans ?_
    · filter_upwards [d.isOpen_compl.eventually_mem v] with z hz l using (hz l).elim
    rw [localDim_singleton Y.atlas]
    exact Nat.cast_nonneg _
  refine (localDim_mono Y.A ?_).trans (finite_at (g.image u) y t)
  filter_upwards [r] with z hz
  rintro ⟨x,hx,rfl⟩
  obtain ⟨F,i,w⟩ := component_through f a hx
  exact ⟨u F,⟨F,⟨i,x,w.1,hx.1,hz⟩,rfl⟩,x,w,rfl⟩

theorem local_jump_bound (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (l : ∀ x ∈ E, f.base x = y → localDim X.A E x ≤ ((n+q : ℕ) : WithBot ℕ∞)) :
    localDim Y.A (jumpOn f E q) y ≤ n :=
  local_jump_bound_at a h fun x hx e => l x hx.1 e

theorem local_image_bound (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (l : ∀ x ∈ E, f.base x = y → localDim X.A E x ≤ n) :
    localDim Y.A (f.base '' E) y ≤ n := by
  rw [← jumpOn_zero]
  exact local_jump_bound a h l

theorem local_higher {M : SheafOfModules.{0} X.R} (h : ProperSupport f.base M)
    (m : Coherent X.R M)
    (l : ∀ x ∈ moduleSupport M, f.base x = y →
      localDim X.A (moduleSupport M) x ≤ ((n+q : ℕ) : WithBot ℕ∞)) :
    localDim Y.A (moduleSupport ((image f q).obj M)) y ≤ n :=
  (localDim_mono Y.A (Eventually.of_forall fun _ u => support_bound h m q u)).trans
    (local_jump_bound (support_analytic_thickening X.T X.atlas m) h l)
end Oka.Grauert.AnalyticSpace.FibreDimension
