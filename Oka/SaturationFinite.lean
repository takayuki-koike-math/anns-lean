module

public import Oka.SaturationRange

/-! Finite global presentations give saturated submodules. Arbitrary submodules admit a finite reduction on each compact set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E F Z : Set Y} {p y : Y} {U V W : Opens Y}
variable (P Q : Submodule (Coeff S ⊤) (Sec M ⊤)) (K L : M.Submodule)
variable {T : Type} (v : T → Sec M ⊤) (s : Sec M ⊤)
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (H : IsStein B) (hM : Coherent S M)
variable (hs : Coherent S (SheafOfModules.unit S))

include D c hM

include b in
theorem finite_reduction (k : IsCompact E) :
    ∃ Q ≤ P, Q.FG ∧ ∀ y ∈ E, localSpan c Q y = localSpan c P y := by
  obtain ⟨F,V,i,h⟩ := Uniformity.compact D c b (family P) hM k
  let f (j : F) := family P j.val
  refine ⟨Submodule.span (Coeff S ⊤) (range f),?_,Submodule.fg_span (finite_range _),?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact j.val.property
  intro y hy
  rw [span_range]
  exact (h y (i hy)).symm

include H hs

theorem range_iff [Fintype T] :
    s ∈ Submodule.span (Coeff S ⊤) (range v) ↔
      ∀ y, atPoint c M y s ∈ Uniformity.spanOf c v y := by
  refine ⟨fun h y => ?_,fun h => ?_⟩
  · rw [← span_range]
    exact element c _ h y
  rw [← tuple_image,Generation.coker (Presentation.project v) D H
    (Presentation.tuples_coherent hs) hM s]
  apply FormalLifts.vanishes c
  intro p hp
  exact (Uniformity.cokernel_zero c v hp s).mpr (h p)

include b in
theorem fg (e : P.FG) : Saturated P := by
  obtain ⟨n,f,rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp e
  refine le_antisymm (fun s hs' => ?_) (unit _)
  rw [mem D c _ b hM] at hs'
  simp only [span_range] at hs'
  exact (range_iff D c f s H hM hs).mpr hs'
end Oka.Grauert.Saturation
