module

public import Oka.SphereConstants
public import Oka.SphereDimension
public import Oka.FiniteLocus

/-! Ranks and vanishing of the higher direct images on the point, with the base scalar action. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveLine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Serre
variable {M : SheafOfModules.{0} O.R}


theorem infinite_fibre (p : Pt) : (Fiber (terminal Sphere) p).Infinite := by
  intro h
  have he : Fiber (terminal Sphere) p = univ :=
    Set.eq_univ_of_forall fun x => Subsingleton.elim (terminal Sphere x) p
  have hi := h.subset (show range (phi false) ⊆ Fiber (terminal Sphere) p by
    rw [he]; exact subset_univ _)
  exact (Set.infinite_range_of_injective (phi_open false).injective) hi

theorem rank_direct (M : SheafOfModules.{0} O.R) (q : ℕ) :
    let _ := sectionsModule point_atlas.scalars (higher M q)
    let _ := complexModule sphere_atlas.scalars M q
    Module.finrank ℂ (Sec (higher M q) ⊤) = Module.finrank ℂ ((under M).H q) := by
  let _ : Nonempty Pt := ⟨⟨0,trivial⟩⟩
  let _ := sectionsModule point_atlas.scalars (higher M q)
  let _ := complexModule ((pull projection.ringMap ⊤).comp point_atlas.scalars) M q
  have he := (pointEquiv projection.ringMap point_atlas.scalars M q).finrank_eq
  rw [projection.scalars sphere_atlas point_atlas] at he
  exact he

theorem rank_R1 :
    let _ := sectionsModule point_atlas.scalars (higher ideal 1)
    Module.finrank ℂ (Sec (higher ideal 1) ⊤) = 1 :=
  (rank_direct ideal 1).trans dimension_h1

theorem rank_R1_finite {D : Set Sphere} (h : D.Finite) (hne : D.Nonempty) :
    let _ := sectionsModule point_atlas.scalars (higher (O.vanishingIdeal D) 1)
    Module.finrank ℂ (Sec (higher (O.vanishingIdeal D) 1) ⊤) = D.ncard - 1 :=
  (rank_direct _ 1).trans (dimension_finite h hne)

theorem point_zero {q : ℕ} (h : Subsingleton ((under M).H q)) :
    IsZero (higher M q) := by
  refine ZeroOn.global (fun p => ⟨⊤,trivial,?_⟩)
  intro U _ s
  by_cases hn : Nonempty U
  · obtain ⟨p⟩ := hn
    have he : U = ⊤ := eq_top_iff.mpr fun y _ => (Subsingleton.elim p.val y) ▸ p.property
    subst U
    exact (comparison M q).injective (h.elim _ _)
  · exact empty_eq _ (fun x hx => hn ⟨x,hx⟩) _ _

theorem higher_zero (h : Coherent O.R M) (n : ℕ) : IsZero (higher M (n+2)) :=
  point_zero (vanishing h n)

theorem structure_zero (n : ℕ) : IsZero (higher O.unit (n+1)) := by
  cases n with
  | zero => exact point_zero h1_structure
  | succ n => exact higher_zero sphere_atlas.coherent n

theorem nonzero : ¬ IsZero (higher ideal 1) := by
  intro h
  have := nontrivial_R1
  obtain ⟨s,hs⟩ := exists_ne (0 : Sec (higher ideal 1) ⊤)
  exact hs (congrArg (fun α => action α ⊤ s) ((IsZero.iff_id_eq_zero _).mp h))


/-- The source, map, fibre and degree all stay fixed. Only the coherent
coefficient ideal varies. Every prescribed nonnegative rank occurs. -/
theorem every_rank (n : ℕ) :
    ∃ M : SheafOfModules.{0} O.R, Coherent O.R M ∧ Coherent point.R (higher M 1) ∧
      (let _ := sectionsModule point_atlas.scalars (higher M 1)
       Module.finrank ℂ (Sec (higher M 1) ⊤) = n) ∧
      IsZero (higher M 0) ∧ ∀ q : ℕ, IsZero (higher M (q+2)) := by
  have hi := Set.infinite_range_of_injective (phi_open false).injective
  obtain ⟨D,_,hd⟩ := hi.exists_subset_card_eq (n+1)
  have he : (D : Set Sphere).Nonempty :=
    Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
  have hm := sphere_atlas.ideal_coherent (sphere_atlas.analytic_finite D.finite_toSet)
  exact ⟨_,hm,direct_coherent hm 1,
    (rank_R1_finite D.finite_toSet he).trans (by rw [ncard_coe_finset,hd]; omega),
    point_zero (hzero_ideal he),higher_zero hm⟩

end Oka.Grauert.ProjectiveLine
