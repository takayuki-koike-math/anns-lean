module

public import ANNS.ChapterIII.DiskCriterionSmooth

/-! # ANNS III.2.88. Fornæss–Narasimhan. Only one implication at singular points of reduced embedded models is an external input. -/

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

open ANNS.OneVariable Tangent Metric

/-- [FN], as cited at ANNS III.2.88, and [GPR], Ch. V, Thm 1.5.
Only a *germ* at a singular point of a reduced quotient in a domain is requested. -/
def SingularDiskInput : Prop :=
  ∀ {d : ℕ} {V : Opens (H d)} (J : DefiningIdeal (model V)) (hc : J.IsCoherent),
    Reduced J.object → ∀ p : J.object.space, SingularAt J.object p →
      ∀ v : J.object.space → WithBot ℝ, UpperSemicontinuous v → DiskTest J.object v →
        PshAt (base (J.model_space hc)) v p

theorem disks_at_singular (input : SingularDiskInput)
    (h : IsComplexSpace R) (hr : Reduced R) (hx : SingularAt R x)
    (hu : UpperSemicontinuous u) (hd : DiskTest R u) :
    PshAt (base h) u x := by
  let a := h.patch x
  have hs : SingularAt a.ideal.object a.center := by
    rintro ⟨n,hn⟩
    apply hx
    exact ⟨n,a.atCenter ▸ hn.open_image a.i⟩
  have hf := input a.ideal a.coherent (ReducedFunctions.reduced_open a.i hr)
    a.center hs (u ∘ a.i.val.base) (hu.comp a.i.val.base.hom.continuous) (hd.comp a.i)
  have hp := open_push h hr a.i a.center (P := ps) (v := u) hf
  rwa [a.atCenter] at hp

theorem disks_reduced (input : SingularDiskInput)
    (h : IsComplexSpace R) (hr : Reduced R)
    (hu : UpperSemicontinuous u) (hd : DiskTest R u) : PshOn (base h) u univ := by
  intro p _
  by_cases hp : NonSingularAt R p
  · exact disks_at_smooth h hr hp hu hd
  exact disks_at_singular input h hr hp hu hd

theorem theorem_2_88 (input : SingularDiskInput) (h : IsComplexSpace R)
    (hu : UpperSemicontinuous u) : PshOn (base h) u univ ↔ DiskTest R u := by
  refine ⟨disk_necessary,fun hd ↦ (reduction_global h (P := ps)).mpr ?_⟩
  exact disks_reduced input _ (reduced R) (hu.comp (topology R).continuous)
    (disk_test_reduction.mp hd)

theorem disks_iff (input : SingularDiskInput) (h : IsComplexSpace R) :
    PshOn (base h) u univ ↔ UpperSemicontinuous u ∧ DiskTest R u :=
  ⟨fun hu ↦ ⟨upperSemicontinuousOn_univ_iff.mp (PshOn.upper hu),disk_necessary hu⟩,
    fun hu ↦ (theorem_2_88 input h hu.1).mpr hu.2⟩

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
