module

public import Oka.HyperCharacteristic
public import Oka.HyperOrdinaryLeray
public import Oka.HyperQuadrantMorse

/-! Leray Morse inequalities for individual sheaves of compact support and separated maps on that support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 173000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c)
variable (m : ComplexMap σ d c)
variable [T2Space Y] {M : SheafOfModules.{0} R}
attribute [local instance] DerivedSections.additive HasDerivedCategory.standard
open scoped Topology ENat

theorem image_compact_sheaf (σ : Arrow R S f) (h : IsCompact (moduleSupport M)) (j : ℕ) :
    IsCompact (moduleSupport (((direct σ).rightDerived j).obj M)) := by
  have g := h.image f.hom.continuous
  exact g.of_isClosed_subset (support_closed _) ((support_direct_closure σ _ _).trans
    g.isClosed.closure_eq.le)

include a b m in
theorem leray_morse (h : IsCompact (moduleSupport M)) (s : SeparatedOnSupport f M) (t : Coherent R M) :
    Numeric.NaturalMorse (Numeric.natSum (fun j => cohomDim c (((direct σ).rightDerived j).obj M))) (cohomDim d M) := by
  let _ := b.analytic.locallyCompact
  let F := ModuleCat.restrictScalars.{0} c
  let _ := restrict_exact c
  have p := properSupport_of_compact f h
  refine Numeric.quadrant_morse F (leraySequence σ ⊤ M) _ _ ?_ ?_ ?_ ?_
  · exact fun i j => first_quadrant (direct σ) (ev S ⊤) M 2 i j le_rfl
  · intro i j
    exact (Numeric.stable F).of_iso (lerayTerm σ ⊤ M i j)
      (finite_ordinary b (image_compact_sheaf σ h j) (fun _ _ _ _ e => disjoint_nhds_nhds.mpr e)
        (a.grauert_on_support b m p s t j) i)
  · exact fun i j => Numeric.size_iso F (lerayTerm σ ⊤ M i j)
  · intro n
    refine ⟨_,⟨globalLimit σ M n⟩,?_⟩
    exact ((pullScalars m).symm.app ((derived R ⊤ n).obj M)).toLinearEquiv.finrank_eq
end Oka.Grauert.Hyper
