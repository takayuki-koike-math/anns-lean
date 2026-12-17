module

public import ANNS.ChapterIII.HomBundleCoefficients

/-! # ANNS III.2.11, III.2.13. Conjugation and holomorphicity of the Hom transitions -/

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

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation A W s)
    {b : ∀ x, V x →ₗ[ℂ] W x}

namespace HomBundle

variable {i i' : P.I} {j j' : Q.I}

theorem change (hi : x ∈ P.U i) (hi' : x ∈ P.U i') (hj : x ∈ Q.U j) (hj' : x ∈ Q.U j')
    (L : H r →L[ℂ] H s) :
    express P Q i' j' x (restore P Q i j x L) =
      (Q.changeL j j' x).comp (L.comp (P.changeL i' i x)) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [express_apply,restore_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,P.changeL_apply hi' hi,Q.changeL_apply hj hj']

theorem change_good (hi : x ∈ P.U i) (hi' : x ∈ P.U i') (hj : x ∈ Q.U j) (hj' : x ∈ Q.U j')
    (L : H r →L[ℂ] H s) :
    A.Good (fun y ↦ express P Q i' j' y (restore P Q i j y L)) x := by
  have h := (Q.changeL_good hj hj').clm_comp
    ((good_const L).clm_comp (P.changeL_good hi' hi))
  apply h.congr
  filter_upwards [(P.U i).isOpen.eventually_mem hi,(P.U i').isOpen.eventually_mem hi',
    (Q.U j).isOpen.eventually_mem hj,(Q.U j').isOpen.eventually_mem hj'] with y h₁ h₂ h₃ h₄
  exact (change P Q h₁ h₂ h₃ h₄ L).symm

def coordinates : Coordinates A (fun x ↦ V x →ₗ[ℂ] W x) (r*s) where
  I := P.I × Q.I
  U ij := P.U ij.1 ⊓ Q.U ij.2
  cover x := by
    obtain ⟨i,hi⟩ := P.cover x
    obtain ⟨j,hj⟩ := Q.cover x
    exact ⟨(i,j),hi,hj⟩
  read ij x := (pack r s).toLinearEquiv.toLinearMap.comp (express P Q ij.1 ij.2 x)
  write ij x := (restore P Q ij.1 ij.2 x).comp (pack r s).symm.toLinearEquiv.toLinearMap
  left ij x h a := by
    change restore P Q _ _ x ((pack r s).symm (pack r s (express P Q _ _ x a))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply,restore_express P Q h.1 h.2]
  right ij x h a := by
    change pack r s (express P Q _ _ x (restore P Q _ _ x ((pack r s).symm a))) = _
    rw [express_restore P Q h.1 h.2,ContinuousLinearEquiv.apply_symm_apply]
  good ij kl _ h k v :=
    (change_good P Q (i := ij.1) (j := ij.2) (i' := kl.1) (j' := kl.2)
      h.1 k.1 h.2 k.2 ((pack r s).symm v)).postcomp ((pack r s).analyticAt _)

abbrev bundle : Object A (r*s) := (coordinates P Q).object

end HomBundle

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
