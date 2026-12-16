module

public import Oka.GlobalConstants
public import Oka.HolomorphicDirect
public import Oka.PointSections

/-! The morphism to the zero-dimensional complex manifold. No assumption that the compact source is Stein. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Serre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}



variable [Subsingleton Y]

def toPoint (f : TopCat.of X ⟶ TopCat.of Y) (a : Atlas A) (B : Functions Y) :
    Map A B f := by
  apply Map.ofPull
  intro D s
  by_cases hD : Nonempty D
  · obtain ⟨p⟩ := hD
    refine ⟨ρ A.R le_top (a.scalars (B.ev p s)),fun x => ?_⟩
    rw [A.res,a.ev_scalars,Subsingleton.elim p (⟨f x,x.property⟩ : D)]
  · exact ⟨0,fun x => (hD ⟨⟨f x,x.property⟩⟩).elim⟩

abbrev Pt := ↥(⊤ : Opens (Fin 0 → ℂ))

abbrev point : Functions Pt := manifold (Fin 0 → ℂ) ⊤

theorem point_atlas : Atlas point := manifold_atlas ⊤

abbrev terminal (X : Type) [TopologicalSpace X] : TopCat.of X ⟶ TopCat.of Pt :=
  TopCat.ofHom ⟨fun _ => ⟨0,trivial⟩,continuous_const⟩

theorem proper_terminal [CompactSpace X] : IsProperMap (terminal X) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨continuous_const,fun D _ => ?_⟩
  by_cases h : (⟨0,trivial⟩ : Pt) ∈ D
  · have e : terminal X ⁻¹' D = univ := Set.eq_univ_of_forall fun _ => h
    rw [e]
    exact isCompact_univ
  · have e : terminal X ⁻¹' D = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ => h
    rw [e]
    exact isCompact_empty

end Oka.Grauert.Serre
