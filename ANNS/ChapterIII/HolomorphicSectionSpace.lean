module

public import ANNS.ChapterIII.BundleOpenSections
public import ANNS.ChapterIII.DolbeaultSheaf

/-! # ANNS III.2.17. The complex vector space of actual holomorphic sections on an arbitrary open. -/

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

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open ANNS.ChapterII.Ringed.Descent.Frame

theorem section_criterion (f : ∀ x : U, V x.val) (u : ∀ x, V x) (he : ∀ y : U, u y.val = f y) :
    P.IsSection U f ↔ ∀ y ∈ U, P.Good u y := by
  rw [P.section_iff]
  refine forall_congr' fun y ↦ forall_congr' fun hy ↦ ?_
  obtain ⟨i,hi⟩ := P.cover y
  rw [P.good_iff hi,P.good_iff hi]
  have h : (fun z ↦ P.read i z (Presentation.extend f z)) =ᶠ[𝓝 y]
      fun z ↦ P.read i z (u z) :=
    (U.isOpen.eventually_mem hy).mono fun z hz ↦
      congrArg (P.read i z) ((extend_eq f ⟨z,hz⟩).trans (he ⟨z,hz⟩).symm)
  exact ⟨fun hv ↦ hv.congr h,fun hv ↦ hv.congr h.symm⟩

def holSpace (U : Opens X) : Submodule ℂ (∀ x : U, V x.val) where
  carrier := {f | P.IsSection U f}
  zero_mem' := by
    apply (P.section_criterion _ 0 (fun _ ↦ rfl)).mpr
    intro x _
    obtain ⟨i,hi⟩ := P.cover x
    apply (P.good_iff hi).mpr
    simp only [Pi.zero_apply,map_zero]
    exact good_const _
  add_mem' {f g} hf hg := by
    apply (P.section_criterion _ (Presentation.extend f + Presentation.extend g)
      (fun y ↦ by rw [Pi.add_apply,extend_eq f y,extend_eq g y]; rfl)).mpr
    intro x hx
    obtain ⟨i,hi⟩ := P.cover x
    apply (P.good_iff hi).mpr
    simp only [Pi.add_apply,map_add]
    exact ((P.good_iff hi).mp ((P.section_iff f).mp hf _ hx)).add
      ((P.good_iff hi).mp ((P.section_iff g).mp hg _ hx))
  smul_mem' c f hf := by
    apply (P.section_criterion _ (c • Presentation.extend f)
      (fun y ↦ by rw [Pi.smul_apply,extend_eq f y]; rfl)).mpr
    intro x hx
    obtain ⟨i,hi⟩ := P.cover x
    apply (P.good_iff hi).mpr
    simp only [Pi.smul_apply,map_smul]
    exact (good_const c).smul ((P.good_iff hi).mp ((P.section_iff f).mp hf _ hx))

abbrev HolSections (U : Opens X) := ↥(P.holSpace U)

def fromSheaf (U : Opens X) : sec P.sheaf U ≃+ P.HolSections U where
  toEquiv := P.sectionsEquiv U
  map_add' _ _ := rfl

def resHol (k : T ≤ U) : P.HolSections U →ₗ[ℂ] P.HolSections T where
  toFun f := ⟨fun y ↦ f.val ⟨y.val,k y.property⟩,
    (P.section_criterion _ (Presentation.extend f.val)
      (fun y ↦ extend_eq f.val ⟨y.val,k y.property⟩)).mpr
        (fun y hy ↦ (P.section_iff _).mp f.property y (k hy))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem resHol_sheaf (k : T ≤ U) (s : sec P.sheaf U) :
    P.resHol k (P.fromSheaf U s) = P.fromSheaf T (P.predicate.restrict k s) := rfl

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
