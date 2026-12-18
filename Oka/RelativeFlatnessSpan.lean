module

public import Oka.RelativeFlatnessFrame

/-! The image of the map from a finite tuple sheaf is the stalkwise span of its defining sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt

theorem projection_range (s : I → Sec M ⊤) (x : X) :
    (linearStalk (Presentation.project s) x).range =
      Submodule.span (X.LocalRing x) (Set.range (fun i => atGerm (s i) x)) := by
  ext z
  have h : Function.Exact (linearStalk (Presentation.project s) x)
      (linearStalk (quotientMap s) x) :=
    ComplexStalk.exact X.scalars x (ShortComplex.exact_cokernel _)
  exact (h z).symm.trans (quotient_ker s x z)

theorem projection_onto (s : I → Sec M ⊤) (x : X) :
    Function.Surjective (linearStalk (Presentation.project s) x) ↔ SpansAt s x := by
  rw [← LinearMap.range_eq_top,projection_range]
  rfl

theorem cover (H : IsStein X.A) (m : Coherent X.R M) (x : X) :
    ∃ (I : Type) (_ : Fintype I) (s : I → Sec M ⊤),
      ∀ᶠ y in 𝓝 x, Function.Surjective (linearStalk (Presentation.project s) y) := by
  obtain ⟨I,t,s,U,k,l⟩ := X.T.compact_theoremA H m (isCompact_singleton (x := x))
  refine ⟨I,t,s,?_⟩
  filter_upwards [U.isOpen.mem_nhds (show x ∈ U from k rfl)] with y hy
  apply (projection_onto _ _).mpr
  have e := LocalRank.germs_generate X.scalars l hy
  have r : LocalRank.germs X.scalars (fun j => rst M le_top (s j)) hy =
      (fun j => atGerm (s j) y) := funext fun j => ComplexStalk.at_res X.scalars _ _ _
  rw [r] at e
  exact e
end Oka.Grauert.AnalyticSpace.RelativeFlatness
