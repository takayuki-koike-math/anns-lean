import ANNS.ChapterIII.DoubleSectionTopology

open TopologicalSpace Filter
open scoped Topology
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentSections

noncomputable section
attribute [local instance] scalarModule sectionMetric

example : functions ≃L[ℂ] ℂ × ℂ := coefficientHomeomorph

example : Module.finrank ℂ functions = 2 := section_finrank

example (a b : ℂ) : coefficientHomeomorph (affine a b) = (a,b) :=
  coefficientHomeomorph.apply_symm_apply (a,b)

example (a b : ℂ) : coefficientHomeomorph.symm (a,b) = affine a b :=
  coefficient_symm a b

example : topology (complexSpace 1) (complexSpace 1).coherent ⊤ =
    TopologicalSpace.induced (fun s : functions ↦ ((read s).fst,(read s).snd)) inferInstance :=
  topology_eq

example (x : (⊤ : Opens point.space)) :
    topology (complexSpace 1) (complexSpace 1).coherent ⊤ <
      TopologicalSpace.induced (fun s : functions ↦ point.value x s) inferInstance :=
  finer_than_residue x

example (s : ℕ → functions) (u : functions) (x : (⊤ : Opens point.space)) :
    Tendsto s atTop (𝓝 u) ↔
      Tendsto (fun i ↦ point.value x (s i)) atTop (𝓝 (point.value x u)) ∧
      Tendsto (fun i ↦ (read (s i)).snd) atTop (𝓝 (read u).snd) :=
  Atlas.DoublePoint.tendsto_iff x

example : ¬ Tendsto (fun _ : ℕ ↦ infinitesimal) atTop (𝓝 (0 : functions)) :=
  nilpotent_invisible.2

example (x : (⊤ : Opens point.space)) :
    Tendsto (fun _ : ℕ ↦ point.value x infinitesimal) atTop (𝓝 (point.value x 0)) :=
  nilpotent_invisible.1 x

#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.scalarModule
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.sectionMetric
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.smul_functions
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.scalar_value
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.residue_fst
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.coeffLinear
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.coefficientHomeomorph
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.coefficient_apply
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.coefficient_symm
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.section_finrank
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.tendsto_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.topology_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.value_continuous
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.finer_than_residue
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.nilpotent_invisible
