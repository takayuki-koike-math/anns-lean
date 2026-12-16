module

public import ANNS.ChapterII.ParallelLinearFrame
public import ANNS.ChapterII.CechBaseGerms

/-! # ANNS II.3.65, II.3.73, II.3.83. Evaluation of arbitrary germs on the actual fiber. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open FunctionRegularity SheafModules BundleConnection.Primal OrderedCech
open Filter Topology
open scoped ContDiff Manifold

variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] {c : CousinData.Cocycle J M B} (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open TopCat.Presheaf OrderedCech.Comparison.BaseMap

abbrev stalkGroup (x : M) := TopCat.Presheaf.stalk (Parallel.sheaf c hc A).obj x

theorem exists_stalkValue (x : M) :
    ∃ e : stalkGroup hc A x ≃+ (Fin r → ℂ),
      ∀ (U : Opens M) (hx : x ∈ U) (z : Parallel.sectionGroup c hc A U),
        e (germ (Parallel.sheaf c hc A).obj U x hx z) = value hc A U x z := by
  obtain ⟨V,hv,_,hV⟩ := shrink E ⊤ x trivial
  let F := (Parallel.sheaf c hc A).obj
  have hb := rigid_germ (Parallel.sheaf c hc A) x hv (fun W ↦ shrink E W _)
    (Parallel.flat_rigid c hc A V)
  let g : Parallel.sectionGroup c hc A V ≃+ stalkGroup hc A x :=
    AddEquiv.ofBijective (germ F V x hv).hom hb
  refine ⟨g.symm.trans (valueEquiv hc A hv).toAddEquiv,?_⟩
  intro U hx z
  let b := g.symm (germ F U x hx z)
  have e : germ F V x hv b = germ F U x hx z := g.apply_symm_apply _
  obtain ⟨W,hw,i,j,h⟩ := germ_eq F x hv hx b z e
  change Parallel.restriction c hc A i.le b = Parallel.restriction c hc A j.le z at h
  change value hc A V x b = _
  rw [← value_restrict hc A i.le b hw,h,value_restrict _ _ _ _ hw]

def stalkValue (x : M) : stalkGroup hc A x ≃+ (Fin r → ℂ) :=
  (exists_stalkValue hc A x).choose

theorem stalkValue_germ {U : Opens M} {x : M} (hx : x ∈ U)
    (z : Parallel.sectionGroup c hc A U) :
    stalkValue hc A x (germ (Parallel.sheaf c hc A).obj U x hx z) = value hc A U x z :=
  (exists_stalkValue hc A x).choose_spec U hx z

end ANNS.ChapterII.LocalDeRham.LinearPull
