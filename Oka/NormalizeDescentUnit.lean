module

public import Oka.NormalizeDescentIso

/-! Identify the canonical degree-zero morphism for modules and derived direct images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}

theorem pullUnit_mono (u : Grauert.Map B A j) (t : Function.Surjective j) :
    Mono (pullUnit u) := by
  constructor
  intro M r s e
  ext U x
  apply sections_injective u t U.unop
  exact congrArg (fun i => action i U.unop x) e

theorem pullUnit_iso (t : Function.Surjective j) (d : ∀ x, DescendsAt u x) :
    IsIso (pullUnit u) := by
  have := pullUnit_mono u t
  have : Epi (pullUnit u) := by
    apply epi_of_lifts
    intro U a p hp
    obtain ⟨b,e⟩ := (sections_bijective (U := U) t (fun x _ => d x)).surjective a
    exact ⟨U,le_rfl,hp,b,by rw [rst_id]; exact e⟩
  exact isIso_of_mono_of_epi _

def derived_zero (t : Function.Surjective j) (d : ∀ x, DescendsAt u x) :
    ((direct u.ringMap).rightDerived 0).obj (SheafOfModules.unit B.R) ≅
      SheafOfModules.unit A.R := by
  have := pullUnit_iso t d
  exact zeroth u.ringMap _ ≪≫ (asIso (pullUnit u)).symm
end Oka.Grauert.Normalize
