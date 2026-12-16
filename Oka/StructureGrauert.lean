module

public import Oka.SectionGrauert

/-! Grauert coherence for the structure sheaf of a complex manifold mapping properly to an arbitrary reduced analytic space. No restriction on the fibre dimension or cohomological degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Stein.Open Montel
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {M : SheafOfModules.{0} A.R}
open Cartan
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (g : Map A B f) (a : Atlas A) (b : Atlas B)
variable (hf : IsProperMap f) (hM : Coherent A.R M)


variable {d : ℕ}



omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem Cut.structure_on_opens (sm : Smooth A) (D : EmbeddingDimensionLE A d) :
    Cut.OnOpens A (SheafOfModules.unit A.R) := by
  intro U W
  let _ := U.isOpen.locallyCompactSpace
  let _ := W.isOpen.locallyCompactSpace
  exact Cut.hol_analytic (Locality.sub_smooth (Locality.sub_smooth sm U) W)
    (Cut.sub_dimension (Cut.sub_dimension D U) W)

include a b hf in
theorem proper_structure (sm : Smooth A) (D : EmbeddingDimensionLE A d) (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj (SheafOfModules.unit A.R)) :=
  proper_of_sections g a b hf a.coherent (Cut.structure_on_opens sm D) q

section
variable [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X]
variable {D : Opens X} {u : TopCat.of D ⟶ TopCat.of Y}

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem manifold_dimension (D : Opens X) :
    EmbeddingDimensionLE (manifold (Fin d → ℂ) D) d := by
  intro p
  let e := chartAt (Fin d → ℂ) p.val
  let U : Opens D := ⟨Subtype.val ⁻¹' e.source,e.open_source.preimage continuous_subtypeVal⟩
  have h : ContMDiffOn 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin d → ℂ) ∞ e e.source :=
    contMDiffOn_chart
  have ht : (ambientOpen D U : Set X) ⊆ e.source := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  let t (i : Fin d) := sectionOfFunction D U (fun x => e x i)
    ((contMDiffOn_pi_module_iff.mp h i).mono ht)
  refine ⟨U,mem_chart_source _ _,t,?_⟩
  intro V hp a
  let g := functionOfSection D V (E := Fin d → ℂ) a
  have hm : HolNear (Fin d → ℂ) g p.val := holNear_section D V a _ ⟨_,hp,rfl⟩
  refine ⟨g ∘ e.symm,in_coordinates (show p.val ∈ e.source from mem_chart_source _ _) hm,
    Eventually.of_forall fun y hy hy' => ?_⟩
  change _ = g (e.symm (e y.val))
  rw [e.left_inv (show y.val ∈ e.source from hy)]
  exact (functionOfSection_value D V (E := Fin d → ℂ) a ⟨y,hy'⟩).symm

omit [LocallyCompactSpace X] in
theorem manifold_grauert (v : Map (manifold (Fin d → ℂ) D) B u)
    (b : Atlas B) (hu : IsProperMap u) (q : ℕ) :
    Coherent B.R (((direct v.ringMap).rightDerived q).obj
      (SheafOfModules.unit (structureSheaf (E := Fin d → ℂ) D))) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  exact proper_structure v (manifold_atlas D) b hu (Montel.smooth D) (manifold_dimension D) q

end

end Oka.Grauert
