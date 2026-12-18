module

public import ANNS.ChapterIII.CuspPullback
public import ANNS.ChapterIII.PrimeDivisor

/-! # ANNS III.2.64. Irreducibility of the global curve by its parametrization -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace PlaneCusp

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Coordinate VanishingOrder Atlas
open scoped ENat Weierstrass

open AnalyticGeometry

def curve : Set (H 2) := {z | z 1 ^ 2 = z 0 ^ 3}

theorem range_path : Set.range path = curve := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact Oka.Cusp.param_mem t
  intro hz
  have hc : swapModel.symm z ∈ Oka.Cusp.curve := hz
  exact ⟨_,(congrArg swapModel (Oka.Cusp.right hc)).trans (swapModel.apply_symm_apply z)⟩

theorem range_prime (f : ℂ → H 2) (hf : ∀ t, AnalyticAt ℂ f t) :
    Components.Irreducible Node.A.object (Set.range f) := by
  have hr : line.Regular Node.A f :=
    fun t ↦ regular_plain.mpr ((line_good.mpr analyticAt_id).postcomp (hf t))
  apply Components.range_irreducible (Atlas.morphism hr)
  rw [Dimension.irreducible_iff_connected (example_2_31_i line.manifold),
    Components.manifold_regular line.manifold]
  exact isConnected_univ (α := ℂ)

theorem curve_irreducible : Components.Irreducible Node.A.object curve := by
  rw [← range_path]
  exact range_prime _ path_analytic

def erase (i : Fin 2) (z : H 2) : H 2 := fun j ↦ if j = i then 0 else z j

theorem axis_irreducible (i : Fin 2) :
    Components.Irreducible Node.A.object (Node.axis i) := by
  have he : Set.range (erase i) = Node.axis i := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact ite_eq_left rfl
    intro hz
    refine ⟨z,funext fun j ↦ ?_⟩
    by_cases e : j = i
    · subst j
      exact (ite_eq_left rfl).trans (Eq.symm hz)
    exact ite_eq_right e
  have hr : Node.A.Regular Node.A (erase i) := by
    intro z
    apply regular_plain.mpr
    apply plain_iff.mpr
    refine (analyticAt_pi_iff (f := fun j (t : H 2) ↦ if j = i then 0 else t j)).mpr ?_
    intro j
    by_cases e : j = i
    · simp only [ite_eq_left e]; exact analyticAt_const
    simp only [ite_eq_right e]
    exact analytic_coord j _
  rw [← he]
  apply Components.range_irreducible (Atlas.morphism hr)
  rw [Dimension.irreducible_iff_connected (example_2_31_i Node.A.manifold),
    Components.manifold_regular Node.A.manifold]
  exact isConnected_univ (α := H 2)

end PlaneCusp

end ANNS.ChapterIII.ComplexGeometry
