module

public import ANNS.ChapterIII.SurfaceFirstBetti
public import ANNS.ChapterIII.HodgeDiamondBoundary
public import ANNS.ChapterIII.KahlerCurve
public import ANNS.ChapterIII.HolomorphicSectionIso

/-! # ANNS III.2.127. The Hodge diamond of a compact Riemann surface and its holomorphic differentials -/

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

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l : ℕ}
set_option synthInstance.maxHeartbeats 240000

open ANNS.AlgebraicTopology
open scoped ContinuousMap

open Dolbeault
variable {d : A.Pure 1} (a : Fundamental.Metric d) [T2Space X] [CompactSpace X]
    [PathConnectedSpace X] {m : ℕ} (e : X ≃ₕ Cell.Surface.Model m)

def oneFormSections (d : A.Pure n) :
    Dol (ProductBundle.bundle A 1) 1 0 ≃ₗ[ℂ] (Tangent.cotangent d).data.HolSections ⊤ := by
  let E := Tangent.valued d 1 (Line.trivial A)
  let F := Tangent.cotangent d
  let h : E.data.sheaf ≅ F.data.sheaf := Tangent.omegaTrivial d 1 ≪≫ Tangent.omegaOne d
  let α := E.data.sectionIso F.data h
  exact (omegaZero d 1 (Line.trivial A)).trans
    ((CategoryTheory.sheafToPresheaf _ _).mapIso α |>.app (Opposite.op ⊤)).toLinearEquiv

include a e in
theorem example_2_127 :
    number A 0 0 = 1 ∧ number A 0 1 = m ∧ number A 1 0 = m ∧ number A 1 1 = 1 ∧
    Module.finrank ℂ ((Tangent.cotangent d).data.HolSections ⊤) = m := by
  have h := a.kahler_curve
  have h₀ := b_one a h
  rw [genus_betti e] at h₀
  have hv : number A 0 1 = m := by omega
  have hw : number A 1 0 = m := (number_symmetry a h 1 0).trans hv
  exact ⟨number_origin a h,hv,hw,number_top a h,
    (oneFormSections d).finrank_eq.symm.trans hw⟩

include a in
theorem surface_betti_two : singularBetti X 2 = 1 := by
  rw [singular_hodge_sum a a.kahler_curve]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    Nat.sub_zero, Nat.sub_self,show 2-1 = (1:ℕ) by decide]
  rw [number_zero a (p := 0) (q := 2) (Or.inr (by decide)),
    number_zero a (p := 2) (q := 0) (Or.inl (by decide)),number_top a a.kahler_curve]

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
