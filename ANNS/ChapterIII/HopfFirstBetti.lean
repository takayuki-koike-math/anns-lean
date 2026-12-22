module

public import ANNS.ChapterIII.HopfCharacter
public import ANNS.ChapterIII.HopfShell

/-! # ANNS III.2.129. The first Betti number and the obstruction to any Kähler metric -/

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

open ANNS.AlgebraicTopology
open scoped ContinuousMap

open ProjectiveTopology ProjectiveTopology.Hopf
variable {c : ℝ} (hc : 0 < c) (hc' : c < 1)

theorem hopf_betti : singularBetti (Space hc hc') 1 = 1 := by
  let := Hopf.path hc hc'
  let := sphere_path
  obtain ⟨v⟩ := (inferInstance : Nonempty S)
  obtain ⟨x⟩ := (inferInstance : Nonempty (Space hc hc'))
  let e := loops hc hc' v x
  let := sphere_character v (Multiplicative ℂ)
  let f := periods x (fun _ : Unit ↦ e.symm (1,Multiplicative.ofAdd 1)) (by
    intro z
    obtain ⟨χ,hχ,h⟩ := character e (z ())
    exact ⟨χ,fun | () => hχ,fun ψ hp ↦ h ψ (hp ())⟩)
  exact f.finrank_eq.trans ((Module.finrank_pi ℂ).trans (by simp))

theorem no_kahler_of_odd [T2Space X] [CompactSpace X] (h : Odd (singularBetti X 1)) :
    ¬g.Kahler := fun hg ↦ (Nat.not_even_iff_odd.mpr h) (odd_betti_even g hg (by decide))

theorem example_2_129 {A : Atlas (Space hc hc')} {d : A.Pure 2}
    (a : Fundamental.Metric d) : ¬a.Kahler := by
  let := Hopf.compact hc hc'
  let := Hopf.hausdorff hc hc'
  exact no_kahler_of_odd a (by rw [hopf_betti]; decide)

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
