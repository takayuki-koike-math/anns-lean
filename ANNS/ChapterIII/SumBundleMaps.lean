module

public import ANNS.ChapterIII.SumBundle
public import ANNS.ChapterIII.BundleSheafMaps

/-! # ANNS p.404. The two inclusions and projections of a holomorphic direct sum. -/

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

namespace DirectSum

theorem good_iff {f : ∀ z, V z × W z} :
    (bundle P Q).data.Good f x ↔ P.Good (fun z ↦ (f z).1) x ∧ Q.Good (fun z ↦ (f z).2) x := by
  obtain ⟨i,hi⟩ := P.cover x
  obtain ⟨j,hj⟩ := Q.cover x
  rw [P.good_iff hi,Q.good_iff hj]
  refine ((coordinates P Q).good_iff (i := (i,j)) ⟨hi,hj⟩).trans
    ⟨fun h ↦ ?_,fun h ↦ coords_good h.1 h.2⟩
  let w := fun z ↦ (P.read i z (f z).1,Q.read j z (f z).2)
  change A.Good (fun z ↦ pack r s (w z)) x at h
  have hw : A.Good w x := (h.postcomp ((pack r s).symm.analyticAt _)).congr
    (Eventually.of_forall fun z ↦ (pack r s).symm_apply_apply (w z))
  exact ⟨hw.postcomp ((ContinuousLinearMap.fst ℂ (H r) (H s)).analyticAt _),
    hw.postcomp ((ContinuousLinearMap.snd ℂ (H r) (H s)).analyticAt _)⟩

theorem zero_section : P.Good (fun _ ↦ 0) x := by
  obtain ⟨i,hi⟩ := P.cover x
  apply (P.good_iff hi).mpr
  simp only [map_zero]
  exact good_const _

theorem inl : P.IsMap (bundle P Q).data (fun x ↦ LinearMap.inl ℂ (V x) (W x)) := by
  apply (P.map_iff _).mpr
  apply compatible_of_good
  intro f x hf
  exact (good_iff P Q (f := fun z ↦ (f z,0))).mpr ⟨hf,zero_section Q⟩

theorem inr : Q.IsMap (bundle P Q).data (fun x ↦ LinearMap.inr ℂ (V x) (W x)) := by
  apply (Q.map_iff _).mpr
  apply compatible_of_good
  intro f x hf
  exact (good_iff P Q (f := fun z ↦ (0,f z))).mpr ⟨zero_section P,hf⟩

theorem fst : (bundle P Q).data.IsMap P (fun x ↦ LinearMap.fst ℂ (V x) (W x)) := by
  apply ((bundle P Q).data.map_iff P).mpr
  apply compatible_of_good
  intro f x hf
  exact ((good_iff P Q (f := f)).mp hf).1

theorem snd : (bundle P Q).data.IsMap Q (fun x ↦ LinearMap.snd ℂ (V x) (W x)) := by
  apply ((bundle P Q).data.map_iff Q).mpr
  apply compatible_of_good
  intro f x hf
  exact ((good_iff P Q (f := f)).mp hf).2

end DirectSum

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
