module

public import ANNS.ChapterIII.NadelIdealBasis
public import ANNS.ChapterIII.NadelHolFramed

/-! # ANNS III.2.135. The image of the sheaf tensor product equals the weighted holomorphic kernel -/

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

namespace Hodge

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

open DisplayProbe
open LocalDolbeault Positivity TensorProduct




open scoped ENNReal


open _root_.ANNS.ChapterIII.ComplexGeometry.Multiplier
variable {C D : X → ℂ} {d : P.Display}


open Plurisubharmonic.PotentialCurrent LocalDolbeault.Patching
open AnalyticGeometry.Integration.Restriction


open WeightedIntegral




open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame
variable {W : X → Type} [∀ y, AddCommGroup (W y)] [∀ y,Module ℂ (W y)]
    [TopologicalSpace (TotalSpace (H r) W)] {Q : Presentation A W r}
    (E : P.Encoding Q p) (d : P.Display)


variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    (ha : E.adapted d)
open MeasureCoefficients


variable [T2Space X] {a : ℕ → P.Metric} (H₀ : IncreasesTo g a s)
open DefiningIdeal


def contractHol (J : DefiningIdeal A.object) (Q : Presentation A W r) (U : Opens X) :
    sec (J.tensorWith Q.sheaf) U →+ sec Q.sheaf U :=
  ((J.multiply Q.sheaf).val.app (Opposite.op (show Opens A.object.space from U))).hom.toAddMonoidHom

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem contract_res (J : DefiningIdeal A.object) (i : T ≤ U)
    (t : sec (J.tensorWith Q.sheaf) U) :
    contractHol J Q T (resM i t) = resM i (contractHol J Q U t) :=
  map_res (J.multiply Q.sheaf) i t

include H₀ in
theorem weighted_contract (t : sec ((s.multiplier g).tensorWith Q.sheaf) U) :
    Weighted g h s (holCurrent E U (contractHol (s.multiplier g) Q U t)) := by
  let J := s.multiplier g
  let R := fun V : Opens X => fun u : sec (J.tensorWith Q.sheaf) V =>
    Weighted g h s (holCurrent E V (contractHol J Q V u))
  have ha (V : Opens X) (a b : sec (J.tensorWith Q.sheaf) V) (h₁ : R V a) (h₂ : R V b) :
      R V (a+b) := by
    unfold R
    rw [map_add,map_add]
    exact weighted_add g h H₀ h₁ h₂
  have hp (V : Opens X) (f : sec J.asModule V) (v : sec Q.sheaf V) : R V (pureTensor f v) := by
    have he : contractHol J Q V (pureTensor f v) = J.sectionScalar f • v :=
      J.multiply_pure Q.sheaf f v
    unfold R
    rw [he]
    apply (weighted_iff_framed g h H₀).mpr
    intro x hx
    obtain ⟨d,hd,k,ha⟩ := E.cover V x hx
    exact ⟨d,k,hd,(hol_framed g E d ha s k _).mpr (read_in_ideal E d J ha k v f)⟩
  have hr {V D : Opens X} (i : D ≤ V) (u : sec (J.tensorWith Q.sheaf) V) (hu : R V u) :
      R D (resM i u) := by
    unfold R
    rw [contract_res,hol_restrict]
    exact restrict_weighted g h hu i
  apply weighted_of_local g h
  intro x hx
  obtain ⟨W,i,hw,hW⟩ := local_induction (M := J.asModule) (N := Q.sheaf) R ha hp hr t hx
  refine ⟨W,i,hw,?_⟩
  unfold R at hW
  rw [contract_res,hol_restrict] at hW
  exact hW

include H₀ in
theorem weighted_lift (v : sec Q.sheaf U) (hv : Weighted g h s (holCurrent E U v)) :
    ∃ t,contractHol (s.multiplier g) Q U t = v := by
  let J := s.multiplier g
  apply lift_mono (J.multiply Q.sheaf) (J.multiply_mono Q.sheaf (flat_coefficients Q))
  intro x hx
  obtain ⟨D,i,f,hd,hf,hm,hT⟩ := hv x hx
  obtain ⟨d,hy,j,ha⟩ := E.cover D x hd
  have hF : Framed s d p 0 ((holCurrent E U v).val ⟨d,j.trans i⟩) :=
    frame_of_represents g h H₀ ⟨hf,hm⟩ hT d j
  exact ⟨d.base,j.trans i,hy,lift_in_basis E d J ha (j.trans i) v
    ((hol_framed g E d ha s (j.trans i) v).mp hF)⟩


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
