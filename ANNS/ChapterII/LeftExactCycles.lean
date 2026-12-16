module

public import ANNS.ChapterII.DerivedDimensionShift

/-! # ANNS II.3.47–49. Comparison with the kernels in the mapped complex -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z

variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type w} [Category.{z} D] [Abelian D] (F : C ⥤ D) [F.Additive]

namespace ResolutionCycles

variable [PreservesFiniteLimits F] (K : CochainComplex C ℕ) (i : ℕ)

abbrev applied : CochainComplex D ℕ := (F.mapHomologicalComplex _).obj K

def cyclesComparison : F.obj (K.cycles i) ≅ (applied F K).cycles i :=
  IsLimit.conePointUniqueUpToIso
    (KernelFork.mapIsLimit _ (K.cyclesIsKernel i (i+1) (by simp)) F)
    ((applied F K).cyclesIsKernel i (i+1) (by simp))

theorem cyclesComparison_i :
    (cyclesComparison F K i).hom ≫ (applied F K).iCycles i = F.map (K.iCycles i) :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (KernelFork.mapIsLimit _ (K.cyclesIsKernel i (i+1) (by simp)) F)
    ((applied F K).cyclesIsKernel i (i+1) (by simp)) WalkingParallelPair.zero

theorem toCycles_comparison :
    F.map (K.toCycles i (i+1)) ≫ (cyclesComparison F K (i+1)).hom =
      (applied F K).toCycles i (i+1) := by
  rw [← cancel_mono ((applied F K).iCycles (i+1)), Category.assoc, cyclesComparison_i,
    ← F.map_comp, HomologicalComplex.toCycles_i, HomologicalComplex.toCycles_i]
  rfl

def zeroCohomology : F.obj (K.cycles 0) ≅ (applied F K).homology 0 :=
  cyclesComparison F K 0 ≪≫ asIso ((applied F K).homologyπ 0)

end ResolutionCycles

end ANNS.ChapterII
