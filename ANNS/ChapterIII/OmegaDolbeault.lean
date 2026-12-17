module

public import ANNS.ChapterIII.OmegaWindows
public import ANNS.ChapterIII.DolbeaultKernel

/-! # ANNS III.2.17. Holomorphic p-forms with values in E as the kernel of the Dolbeault differential. -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector TensorProduct

namespace Tangent

open HolBundle.Presentation Bidegree Bidegree.WithFrame
variable {A : Atlas X} (h : A.Pure n) {x : X} {p r : ℕ}

variable (p : ℕ) (E : Object A r)

def omegaEncoding : E.data.Encoding (valued h p E).data p where
  read := omegaRead h p E
  degree a _ _ v i := readAt_degree h a.chart (a.extract _ i v)
  transform a b _ ha hb := omegaRead_change h p E a b ha hb
  adapted a := ∃ z i U, a = omegaWindow h E z i U
  cover U x hx := by
    obtain ⟨i,hi⟩ := E.data.cover x
    exact ⟨omegaWindow h E x i U,⟨⟨h.mem x,hi⟩,hx⟩,fun _ h ↦ h.2,x,i,U,rfl⟩
  injective := by
    rintro _ ⟨z,i,U,rfl⟩ x hx
    exact omegaRead_injective h p E hx
  full := by
    rintro _ ⟨z,i,U,rfl⟩ x hx
    exact omegaRead_surjective h p E hx
  good := by
    rintro _ ⟨z,i,U,rfl⟩ x hx
    exact omegaRead_good h p E hx

/-- Complex-linear on every open set, including the empty set. -/
def omegaKernel (U : Opens X) :
    (valued h p E).data.HolSections U ≃ₗ[ℂ] E.data.Kernel U p :=
  (omegaEncoding h p E).kernelEquiv U

theorem omegaKernel_eval {U : Opens X} (u : (valued h p E).data.HolSections U)
    (a : E.data.Display) (ha : x ∈ a.base) (hu : x ∈ U) (i : Fin r) :
    Form.point (omegaKernel h p E U u).val a x i =
      readAt h p a.chart x (a.extract x i (u.val ⟨x,hu⟩)) :=
  (omegaEncoding h p E).toForm_apply u a ha hu i

/-- In the notation of III.2.14, as sections of the module sheaf. -/
def omegaSections (U : Opens X) :
    ANNS.ChapterII.Ringed.Descent.Frame.sec (omegaWith h p E) U ≃+ E.data.Kernel U p :=
  (omegaEncoding h p E).sections U

theorem omegaSections_restrict {U T : Opens X} (k : T ≤ U)
    (u : ANNS.ChapterII.Ringed.Descent.Frame.sec (omegaWith h p E) U) :
    (omegaSections h p E T ((valued h p E).data.predicate.restrict k u)).val =
      E.data.restrictForm p 0 k (omegaSections h p E U u).val :=
  (omegaEncoding h p E).sections_restrict k u

def omegaKernelIso :
    (valued h p E).data.sectionSheaf ≅ kernel (E.data.dolbeault p 0) :=
  (omegaEncoding h p E).kernelIso

theorem omegaKernelIso_ι :
    (omegaKernelIso h p E).hom ≫ kernel.ι (E.data.dolbeault p 0) =
      (omegaEncoding h p E).inclusion :=
  (omegaEncoding h p E).kernelIso_ι

theorem omega_exact (U : Opens X) :
    LinearMap.range ((omegaEncoding h p E).toForm U) =
      LinearMap.ker (E.data.dbar U p 0) :=
  (omegaEncoding h p E).image U

end Tangent


end ANNS.ChapterIII.ComplexGeometry
