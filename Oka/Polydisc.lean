module

public import Oka.PrincipalVanishing

/-! Polydiscs of arbitrary dimension, centres and radii, in continuous linear coordinates. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
open Metric
variable {ι : Type} [Fintype ι]
variable (e : V ≃L[ℂ] (ι → ℂ)) (c : ι → ℂ) (r : ι → ℝ)


def axes : Axes V where
  idx := ι
  l i := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  e i := e.symm (Pi.single i 1)
  self i := by change e (e.symm _) _ = _; rw [e.apply_symm_apply,Pi.single_eq_same]
  other i j h := by change e (e.symm _) _ = _; rw [e.apply_symm_apply,Pi.single_eq_of_ne h]
  sep h := e.injective (funext h)

def poly (e : V ≃L[ℂ] (ι → ℂ)) (c : ι → ℂ) (r : ι → ℝ) : Opens V :=
  ⟨{x | ∀ i, e x i ∈ ball (c i) (r i)},by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_ball.preimage
      ((continuous_apply i).comp e.continuous))⟩

def closedPoly : Set V := {x | ∀ i, e x i ∈ closedBall (c i) (r i)}

theorem poly_convex : Convex ℝ (poly e c r : Set V) := by
  change Convex ℝ {x | ∀ i, e x i ∈ ball (c i) (r i)}
  rw [ofPred_forall]
  exact convex_iInter (fun i => (convex_ball (c i) (r i)).linear_preimage
    (((axes e).l i).restrictScalars ℝ).toLinearMap)

omit [Fintype ι] in
theorem closedPoly_brick : Brick (axes e) (closedPoly e c r) := by
  constructor
  · have h : closedPoly e c r = e.symm '' {x : ι → ℂ | ∀ i, x i ∈ closedBall (c i) (r i)} := by
      ext x
      simp [closedPoly,ContinuousLinearEquiv.image_symm_eq_preimage]
    rw [h]
    exact (isCompact_pi_infinite (fun i => isCompact_closedBall (c i) (r i))).image e.symm.continuous
  · unfold closedPoly
    rw [ofPred_forall]
    exact convex_iInter (fun i => (convex_closedBall (c i) (r i)).linear_preimage
      (((axes e).l i).restrictScalars ℝ).toLinearMap)
  · intro i x hx y hy j
    change (axes e).l j ((axes e).mix i x y) ∈ _
    rw [Axes.coord_mix]
    split
    · exact hy j
    · exact hx j

variable {D : Opens V}

def radialExhaustion (ρ : ℕ → ι → ℝ) (hρ : ∀ n i, ρ n i < ρ (n+1) i)
    (hD : ∀ n, (poly e c (ρ n) : Set V) ⊆ D) (hc : ∀ x : D, ∃ n, x.val ∈ poly e c (ρ n)) :
    Exhaustion (axes e) D where
  K n := closedPoly e c (ρ n)
  L n := inside D (poly e c (ρ (n+1)))
  brick n := closedPoly_brick _ _ _
  inner n := by
    have h : closedPoly e c (ρ n) ⊆ poly e c (ρ (n+1)) :=
      fun _ hx i => mem_ball.mpr ((mem_closedBall.mp (hx i)).trans_lt (hρ n i))
    exact inside_near (h.trans (hD _)) (fun _ hx => (poly _ _ _).isOpen.mem_nhds (h hx))
  outer n := (region_inside _ _).trans (fun _ hx i => ball_subset_closedBall (hx i))
  cover x := by
    obtain ⟨n,hn⟩ := hc x
    refine ⟨n,show x.val ∈ interior (poly e c (ρ (n+1)) : Set V) from ?_⟩
    rw [(poly e c (ρ (n+1))).isOpen.interior_eq]
    exact fun i => ball_subset_ball (hρ n i).le (hn i)

def polyExhaustion : Exhaustion (axes e) (poly e c r) := by
  let ρ := fun (n : ℕ) (i : ι) => r i - (1/2:ℝ)^n
  refine radialExhaustion e c ρ ?_ ?_ ?_
  · intro n i
    apply sub_lt_sub_left
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
  · exact fun n _ hx i => ball_subset_ball (sub_le_self _ (by positivity)) (hx i)
  · intro x
    apply Eventually.exists (f := atTop)
    change ∀ᶠ n in atTop, ∀ i, dist (e x.val i) (c i) < ρ n i
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun n => ρ n i) atTop (𝓝 (r i)) := by
      simpa [ρ] using (tendsto_const_nhds (x := r i)).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    exact ht.eventually (lt_mem_nhds (mem_ball.mp (x.property i)))

variable [FiniteDimensional ℂ V]

theorem poly_vanishing (n : ℕ) : Subsingleton ((O (poly e c r)).H (n+1)) :=
  structure_vanishing (polyExhaustion e c r) n

abbrev polydisc (c : ι → ℂ) (r : ι → ℝ) := poly (ContinuousLinearEquiv.refl ℂ _) c r

theorem polydisc_vanishing (n : ℕ) : Subsingleton ((O (polydisc c r)).H (n+1)) :=
  poly_vanishing _ _ _ _


def wholeExhaustion (e : V ≃L[ℂ] (ι → ℂ)) : Exhaustion (axes e) ⊤ := by
  refine radialExhaustion e 0 (fun n _ => (n : ℝ)) (fun n _ => by simp)
    (fun _ _ _ => trivial) ?_
  intro x
  apply Eventually.exists (f := atTop)
  apply (eventually_all (p := fun i (n : ℕ) => e x.val i ∈ ball ((0 : ι → ℂ) i) (n : ℝ))).mpr
  exact fun i => (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (dist (e x.val i) _))

theorem affine_vanishing (n : ℕ) : Subsingleton ((O (⊤ : Opens V)).H (n+1)) :=
  structure_vanishing (wholeExhaustion (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv) n

def twoAxes := (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm

abbrev bidisc (a b : ℝ) := poly twoAxes 0 ![a,b]

theorem bidisc_eq (a b : ℝ) :
    (bidisc a b : Set (ℂ × ℂ)) = ball (0:ℂ) a ×ˢ ball (0:ℂ) b := by
  ext x
  constructor
  · exact fun h => ⟨h 0,h 1⟩
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2

theorem bidisc_vanishing (a b : ℝ) (n : ℕ) : Subsingleton ((O (bidisc a b)).H (n+1)) :=
  poly_vanishing _ _ _ _

end Oka.Cartan
