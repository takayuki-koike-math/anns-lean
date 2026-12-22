module

public import ANNS.ChapterIII.FiberPowerTrivialization
public import ANNS.ChapterIII.FiberLineConstants

/-! # ANNS III.2.205. The two topological isomorphisms on the right derived H⁰ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Line

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {m : ℕ}
variable {P u} (t : Trivializes P u m) (hm : 0 < m)
open Topology

abbrev HZero (P : HolBundle.Presentation B V 1) (A : Opens ℂ) :=
  Scalar.cohomology P.total (domain P A) 0

abbrev zeroScalars (P : HolBundle.Presentation B V 1) (A : Opens ℂ) : Module ℂ (HZero P A) :=
  Scalar.scalars P.total (domain P A) 0

attribute [local instance] zeroScalars

abbrev zeroTopology (P : HolBundle.Presentation B V 1) (A : Opens ℂ) :
    TopologicalSpace (HZero P A) :=
  Scalar.zeroTopology P.total (complex P) (domain P A)

def evaluate (P : HolBundle.Presentation B V 1) (A : Opens ℂ) (s : HZero P A) :=
  values P A (Scalar.identify P.total (complex P) (domain P A) s)

theorem zero_induced : zeroTopology P A = TopologicalSpace.induced (evaluate P A) inferInstance :=
  by
    let _ := compactOpen P A
    let _ := zeroTopology P A
    exact ((Scalar.embedding P.total (complex P) (domain P A)).comp
      (Scalar.zeroIso P.total (complex P) (domain P A)).toHomeomorph.isEmbedding).isInducing.eq_induced

theorem Trivializes.normalized (t : Trivializes P u m) (p : Represents P a)
    (h : P.IsUnitaryFlat) : Normalized (adjust a u) m := by
  intro i j x hi hj
  have d := (t i (Line.insert P u j x 1) hi).symm.trans (t.insert hj 1)
  rw [p.coord_change u h hi hj,mul_one,one_pow] at d
  exact d

variable [CompactSpace X] [ConnectedSpace X]

def infiniteIso (h : P.IsUnitaryFlat) (r : Radial A) (hn : ¬ IsOfFinAddOrder (line P)) :
    let _ := zeroTopology P A
    ℂ ≃L[ℂ] HZero P A :=
  let _ := zeroTopology P A
  let _ := compactOpen P A
  (constIso h r hn).trans (Scalar.zeroIso P.total (complex P) (domain P A)).symm

theorem infiniteIso_apply (h : P.IsUnitaryFlat) (r : Radial A)
    (hn : ¬ IsOfFinAddOrder (line P)) (c : ℂ) (y : domain P A) :
    let _ := zeroTopology P A
    evaluate P A (infiniteIso h r hn c) y = c := by
  let _ := zeroTopology P A
  let _ := compactOpen P A
  let e := Scalar.identify P.total (complex P) (domain P A)
  change values P A (e (e.symm (constIso h r hn c))) y = c
  rw [e.apply_symm_apply]
  exact constIso_apply h r hn c y

def finiteIso (h : P.IsUnitaryFlat) (hm : 0 < m) (e : addOrderOf (line P) = m)
    (t : Trivializes P u m) (r : Radial A) :
    let _ := zeroTopology P A
    Kazama.Space (powerImage A hm) ≃L[ℂ] HZero P A := by
  let _ := zeroTopology P A
  let _ := compactOpen P A
  let p := (represents h).choose_spec
  exact (p.iso h hm r e (t.normalized p h)).trans
    (Scalar.zeroIso P.total (complex P) (domain P A)).symm

theorem finiteIso_apply (h : P.IsUnitaryFlat) (hm : 0 < m) (e : addOrderOf (line P) = m)
    (t : Trivializes P u m) (r : Radial A) (g : Kazama.Space (powerImage A hm)) (y : domain P A) :
    let _ := zeroTopology P A
    evaluate P A (finiteIso h hm e t r g) y = Kazama.values _ g (t.map hm r y) := by
  let _ := zeroTopology P A
  let _ := compactOpen P A
  let d := Scalar.identify P.total (complex P) (domain P A)
  change values P A (d (d.symm (t.pull hm r g))) y = _
  rw [d.apply_symm_apply]
  exact t.pull_eval hm r g y

end ANNS.ChapterIII.FiberExpansion.Line

