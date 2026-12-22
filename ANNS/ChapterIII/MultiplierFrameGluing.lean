module

public import ANNS.ChapterIII.MultiplierMetric
public import ANNS.ChapterIII.MultiplierRepresentatives
public import ANNS.ChapterIII.PositiveSingularWeights

/-! # ANNS III.2.133. Independence from the chosen representative and the frame -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)


namespace SingularMetric
open MeasureTheory HodgeVolume Multiplier
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
variable (s : P.SingularMetric) (a : P.Display)


theorem multiplier_congr {t : P.SingularMetric} (he : s.Equivalent t) :
    s.multiplier g = t.multiplier g := by
  apply DefiningIdeal.ext_stalk
  intro y
  obtain ⟨d,hd⟩ := P.displays_cover y
  have ha : (fun z ↦ (s.weight d z : EReal)) =ᵐ[(dV g).restrict (d.base : Set X)]
      (fun z ↦ (t.weight d z : EReal)) := by
    apply Hodge.display_ae g d
    filter_upwards [he d] with z hz
    exact congrArg (fun q : ℝ ↦ (q : EReal)) hz
  apply Ideal.ext
  intro z
  obtain ⟨U,hu,f,rfl⟩ := A.object.space.presheaf.exists_germ_eq z
  rw [s.multiplier_germ g d hd hu f,t.multiplier_germ g d hd hu f]
  exact Multiplier.ae_iff hd ha

def classMultiplier : AlmostEverywhere P → DefiningIdeal A.object :=
  Quotient.lift (s := aeRelation P) (fun h : P.SingularMetric ↦ h.multiplier g) (fun h _ he ↦ h.multiplier_congr g he)

theorem at_representative {u : X → WithBot ℝ} (hr : s.RepresentsWeight a u)
    (hx : x ∈ a.base) (hu : x ∈ U) (f : A.Ring U) :
    A.object.space.presheaf.germ U x hu f ∈ (s.multiplier g).atPoint x ↔
    Near (dV g) (Multiplier.extended ∘ u) (Atlas.extend f) x := by
  rw [s.multiplier_germ g a hx hu f]
  apply Multiplier.ae_iff hx
  apply Hodge.display_ae g a
  filter_upwards [hr.ae] with z hz
  exact congrArg Multiplier.extended hz.symm

theorem at_psh_weight (hp : s.Semipositive) (hx : x ∈ a.base)
    (hu : x ∈ U) (f : A.Ring U) :
    A.object.space.presheaf.germ U x hu f ∈ (s.multiplier g).atPoint x ↔
    Near (dV g) (Multiplier.extended ∘ s.pshWeight a hp) (Atlas.extend f) x :=
  s.at_representative g a (s.represents_weight a hp) hx hu f

end SingularMetric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
