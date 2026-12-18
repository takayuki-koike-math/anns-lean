module

public import Oka.ForsterCentered

/-! Simultaneous generation of all maximal ideals by a common system of 2d+1 centered global functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace First
open IsLocalRing StalkRing
variable {I : Type} [Fintype I]

def CoordinatesAt (s : I → Coeff X.R ⊤) (x : X) : Prop :=
  maximalIdeal (X.LocalRing x) = Ideal.span (Set.range fun i =>
    global X.R x (s i) - X.scalarAt x (X.residue x (global X.R x (s i))))

theorem coordinates_of_span (s : I → Coeff X.R ⊤) (x : X)
    (h : Submodule.span ℂ (Set.range (sectionJet (M := unit X) x ∘ s)) = ⊤) :
    CoordinatesAt s x := by
  refine center_span (X.residue x) (X.scalarAt x) (X.residue_scalar x) (maximal_iff x)
    (fun i => global X.R x (s i)) ?_
  intro z
  rw [← Fintype.range_linearCombination,LinearMap.range_eq_top] at h
  obtain ⟨a,ha⟩ := h (scalarJet x z)
  refine ⟨a,(scalar_zero x _).mp ?_⟩
  rw [map_sub,map_sum,sub_eq_zero]
  rw [Fintype.linearCombination_apply] at ha
  rw [← ha]
  exact Finset.sum_congr rfl fun i _ =>
    (congrArg (a i • ·) (scalar_global x (s i))).symm.trans (scalar_scale x _ _).symm

theorem coordinates (H : IsStein X.A) (D : ChartsLE X d) :
    ∃ s : Fin (2*d+1) → Coeff X.R ⊤, ∀ x, CoordinatesAt s x := by
  have k := generators H X.coherent D (unit_bound X)
  rw [show 1 * (d+1) + d = 2*d+1 by omega] at k
  obtain ⟨s,hs⟩ := k
  exact ⟨s,fun x => coordinates_of_span s x (hs x)⟩

end First
end Oka.Grauert.Forster
