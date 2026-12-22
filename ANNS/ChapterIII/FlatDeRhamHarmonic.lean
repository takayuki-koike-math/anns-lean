module

public import ANNS.ChapterIII.HodgeCycleSplit

/-! # ANNS III.2.126. The harmonic representative isomorphism and the twisted Hodge decomposition -/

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
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

variable [T2Space X] [CompactSpace X]
open Dolbeault

def harmonicClass (k : ℕ) : totalHarmonic g u.metric k →ₗ[ℂ] Group u k :=
  (toClass u k).comp (Submodule.inclusion (harmonic_closed g u))

theorem harmonicClass_bijective (hg : g.Kahler) (k : ℕ) :
    Bijective (harmonicClass g u k) := by
  constructor
  · intro v w e
    have h := (toClass_eq u (Submodule.inclusion (harmonic_closed g u) v)
      (Submodule.inclusion (harmonic_closed g u) w)).mp e
    exact Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp
      (harmonic_disjoint g u hg k) _ (Submodule.sub_mem _ v.property w.property) h))
  · intro c
    obtain ⟨v,rfl⟩ := toClass_surjective u k c
    have h : v.val ∈ totalHarmonic g u.metric k ⊔ boundaries u k :=
      (le_of_eq (hodge_cycles g u hg k)) v.property
    obtain ⟨z,hz,d,hd,e⟩ := Submodule.mem_sup.mp h
    refine ⟨⟨z,hz⟩, Eq.symm ((toClass_eq u v ⟨z,harmonic_closed g u hz⟩).mpr ?_)⟩
    change v.val - z ∈ boundaries u k
    rwa [← e,add_sub_cancel_left]

def harmonicEquiv (hg : g.Kahler) (k : ℕ) : totalHarmonic g u.metric k ≃ₗ[ℂ] Group u k :=
  LinearEquiv.ofBijective _ (harmonicClass_bijective g u hg k)

abbrev DolPieces (P : Presentation A V r) (k : ℕ) :=
  ∀ i : Fin (k+1), Dol P i.val (k-i.val)

def decomposition (hg : g.Kahler) (k : ℕ) : DolPieces P k ≃ₗ[ℂ] Group u k :=
  let e : DolPieces P k ≃ₗ[ℂ] HarmonicPieces g u.metric k :=
    LinearEquiv.piCongrRight fun i ↦ (harmonicIso g u.metric i.val (k-i.val)).symm
  (e.trans (harmonicSum g u hg k)).trans (harmonicEquiv g u hg k)

include g in
theorem finite_group (hg : g.Kahler) (k : ℕ) :
    FiniteDimensional ℂ (Group u k) := by
  let := finite_total_harmonic g u hg k
  let e := harmonicEquiv g u hg k
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
