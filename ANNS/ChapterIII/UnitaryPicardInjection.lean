module

public import ANNS.ChapterIII.PhaseCoboundary
public import ANNS.ChapterII.CechFirstGlobal

/-! # ANNS III.2.130. III.2.130 for both the Čech colimit and sheaf cohomology on arbitrary compact complex spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

namespace FlatLines
open Plurisubharmonic.Poles
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
open scoped Classical
set_option synthInstance.maxHeartbeats 260000

variable {ι : Type} {O : ι → Opens R.space} {c : Comparison.A (loc R) O 1}
    {b : Comparison.A (hol R) O 0}

theorem kernel_zero [CompactSpace R.space] (a : IsComplexSpace R)
    (z : Global (loc R) 1) (hz : globalCoeff (inclusion R) 1 z = 0) : z = 0 := by
  obtain ⟨D,w,rfl⟩ := global_rep (loc R) 1 z
  obtain ⟨f,hf,rfl⟩ := cl_surj w
  rw [globalCoeff_leg,cl_cm] at hz
  have he := exercise_II_3_ii (hol R) D.total (hz.trans (map_zero _).symm)
  obtain ⟨b,hb⟩ := (cl_zero_iff _ _).mp he
  rw [(cl_zero_iff f hf).mpr (lift_coboundary a D.total hb),map_zero]

theorem lemma_2_130 [CompactSpace R.space] (a : IsComplexSpace R) :
    Function.Injective (I R) := by
  intro x y he
  apply sub_eq_zero.mp
  apply kernel_zero a
  rw [← I_cech,map_sub,he,sub_self,map_zero]

def comparison (F : AbSheaf R.space.toTopCat) : Global F 1 ≃+ Hs F 1 :=
  AddEquiv.ofBijective (globalMap F 1).hom
    ((ConcreteCategory.isIso_iff_bijective _).mp (global_degree_one_iso _))

def sheafI (R : LocRingSpC) : Hs (loc R) 1 →+ Descent.Pic R.space.toRingedSpace :=
  (I R).comp (comparison (R := R) (loc R)).symm.toAddMonoidHom

theorem sheafI_map (x : Hs (loc R) 1) :
    globalMap (hol R) 1 (Descent.remark_3_104 _ (sheafI R x)) =
      Sheaf.H.map (inclusion R) 1 x := by
  let e := comparison (R := R) (loc R)
  change globalMap _ _ (Descent.remark_3_104 _ (I R (e.symm x))) = _
  rw [I_cech,global_natural]
  exact congrArg (Sheaf.H.map (inclusion R) 1) (e.apply_symm_apply x)

theorem sheaf_injective [CompactSpace R.space] (a : IsComplexSpace R) :
    Function.Injective (sheafI R) :=
  (lemma_2_130 a).comp (comparison (R := R) (loc R)).symm.injective

end FlatLines

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
