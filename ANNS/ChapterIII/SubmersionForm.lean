module

public import ANNS.ChapterIII.SubmersionCompletion
public import ANNS.ChapterIII.BiholomorphicGerm

/-! # ANNS III.2.7. Holomorphic submersion coordinates with the prescribed last entries -/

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

open Atlas
namespace Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

theorem submersion_form {f : H n → H r} {z : H n} {D : Set (H n)}
    (hf : AnalyticAt ℂ f z) (hs : Function.Surjective (fderiv ℂ f z))
    (h0 : f z = 0) (hD : D ∈ 𝓝 z) :
    ∃ m, n = m+r ∧ ∃ φ : OpenPartialHomeomorph (H n) (H (m+r)),
      z ∈ φ.source ∧ φ.source ⊆ D ∧ φ z = 0 ∧
      AnalyticOnNhd ℂ φ φ.source ∧ AnalyticOnNhd ℂ φ.symm φ.target ∧
      ∀ y, last m r (φ y) = f y := by
  obtain ⟨m,hn,P,hP⟩ := complete_rows _ hs
  let e := (blocks m r).symm
  let Φ := fun x ↦ e (P x - P z,f x)
  have hΦ : AnalyticAt ℂ Φ z :=
    (e.analyticAt _).comp (((P.analyticAt z).sub analyticAt_const).prod hf)
  have hd : Function.Bijective (fderiv ℂ Φ z) := by
    have h := (e.hasFDerivAt).comp z (((P.hasFDerivAt).sub_const (P z)).prodMk
      hf.differentiableAt.hasFDerivAt)
    rw [show fderiv ℂ Φ z = _ from h.fderiv]
    exact e.bijective.comp hP
  obtain ⟨G,U,V,hz,_,hu,_,h⟩ := Biholomorphic.local_inverse hΦ hd hD (univ_mem)
  refine ⟨m,hn,h.homeo,hz,hu,?_,h.forward,h.backward,fun y ↦ ?_⟩
  · change e (P z - P z,f z) = 0
    rw [sub_self,h0]
    exact map_zero e
  · exact congrArg Prod.snd ((blocks m r).apply_symm_apply (P y-P z,f y))

end Slice

end ANNS.ChapterIII.ComplexGeometry
