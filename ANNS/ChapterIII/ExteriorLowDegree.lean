module

public import ANNS.ChapterIII.ExteriorBundle
public import ANNS.ChapterIII.TrivialLineSheaf
public import ANNS.ChapterIII.BundleSheafIso

/-! # ANNS pp.408–409. Canonical holomorphic identifications in degrees zero and one. -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame

namespace Exterior

open exteriorPower

theorem good_iff {i : P.I} (hi : x ∈ P.U i)
    {u : ∀ z, ↥(⋀[ℂ]^k (V z))} :
    (bundle P k).data.Good u x ↔
      A.Good (fun z ↦ pack r k (exteriorPower.map k (P.read i z) (u z))) x :=
  (coordinates P k).good_iff (i := i) hi

theorem good_zero {u : ∀ z, ↥(⋀[ℂ]^0 (V z))} (hu : (bundle P 0).data.Good u x) :
    A.Good (fun z ↦ zeroEquiv ℂ (V z) (u z)) x := by
  obtain ⟨i,hi⟩ := P.cover x
  let e := ((pack r 0).symm.trans (zeroEquiv ℂ (H r))).toContinuousLinearEquiv
  apply (((good_iff P hi).mp hu).postcomp (e.analyticAt _)).congr
  filter_upwards with z
  change zeroEquiv ℂ (H r) ((pack r 0).symm (pack r 0
    (exteriorPower.map 0 (P.read i z) (u z)))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun (zeroEquiv_naturality (P.read i z)) (u z)

theorem good_one {u : ∀ z, ↥(⋀[ℂ]^1 (V z))} (hu : (bundle P 1).data.Good u x) :
    P.Good (fun z ↦ oneEquiv ℂ (V z) (u z)) x := by
  obtain ⟨i,hi⟩ := P.cover x
  let e := ((pack r 1).symm.trans (oneEquiv ℂ (H r))).toContinuousLinearEquiv
  apply (P.good_iff hi).mpr
  apply (((good_iff P hi).mp hu).postcomp (e.analyticAt _)).congr
  filter_upwards with z
  change oneEquiv ℂ (H r) ((pack r 1).symm (pack r 1
    (exteriorPower.map 1 (P.read i z) (u z)))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun (oneEquiv_naturality (P.read i z)) (u z)

def zeroIso : (bundle P 0).data.Iso (ProductBundle.bundle A 1) := by
  refine ⟨fun x ↦ (zeroEquiv ℂ (V x)).trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm,?_⟩
  apply ((bundle P 0).data.map_iff _).mpr
  apply compatible_of_good
  intro u x h
  apply ProductBundle.good_iff.mpr
  exact good_pi.mpr fun _ ↦ good_zero P (u := u) h

def oneIso : (bundle P 1).data.Iso P := by
  refine ⟨fun x ↦ oneEquiv ℂ (V x),?_⟩
  apply ((bundle P 1).data.map_iff P).mpr
  apply compatible_of_good
  intro u x h
  exact good_one P (u := u) h

def zeroSheaf : (bundle P 0).sheaf ≅ InternalHom.scalars (InternalHom.space A.functions) :=
  (bundle P 0).data.sheafIso _ (zeroIso P) ≪≫ ProductBundle.lineIso A

end Exterior

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
