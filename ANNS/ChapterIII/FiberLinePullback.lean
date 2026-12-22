module

public import ANNS.ChapterIII.FiberLinePower

/-! # ANNS III.2.205. Pullback to the actual sections, with the compact-open topology -/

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

def Trivializes.lift (t : Trivializes P u m) (hm : 0 < m) (r : Radial A) (g : Kazama.Space (powerImage A hm)) : Sections P A :=
  Scalar.make P.total (complex P) (domain P A)
    (Kazama.extend (Kazama.values _ g) ∘ power P u m)
    (t.composition hm r (Kazama.analytic g))

theorem Trivializes.lift_eval (t : Trivializes P u m) (hm : 0 < m) (r : Radial A) (g : Kazama.Space (powerImage A hm)) (y : domain P A) :
    values P A (t.lift hm r g) y = Kazama.values _ g (t.map hm r y) :=
  Kazama.extend_eq _ (t.maps hm r y.property)

def Trivializes.pull (t : Trivializes P u m) (hm : 0 < m) (r : Radial A) :
    Kazama.Space (powerImage A hm) →ₗ[ℂ] Sections P A where
  toFun := t.lift hm r
  map_add' f g := by
    apply ext P
    intro y
    simp only [Trivializes.lift_eval,map_add,ContinuousMap.add_apply]
  map_smul' c f := by
    apply ext P
    intro y
    simp only [Trivializes.lift_eval,map_smul,ContinuousMap.smul_apply,RingHom.id_apply]

theorem Trivializes.pull_eval (t : Trivializes P u m) (hm : 0 < m) (r : Radial A) (g : Kazama.Space (powerImage A hm)) (y : domain P A) :
    values P A (t.pull hm r g) y = Kazama.values _ g (t.map hm r y) :=
  t.lift_eval hm r g y

theorem Trivializes.pull_continuous (t : Trivializes P u m) (hm : 0 < m) (r : Radial A) :
    let _ := compactOpen P A
    Continuous (t.pull hm r) := by
  let _ := compactOpen P A
  apply continuous_induced_rng.mpr
  exact ((ContinuousMap.compCLM ℂ ℂ (t.map hm r)).comp (Kazama.values _)).continuous.congr
    fun g => ContinuousMap.ext fun y => (t.pull_eval hm r g y).symm

def Represents.fiber (p : Represents P a) (h : P.IsUnitaryFlat) (r : Radial A)
    (u : P.I → Torus) (hi : x ∈ P.U i) : C(↥A,↥(domain P A)) :=
  ⟨fun w => ⟨insert P u i x w.val,(p.insert_mem u h r hi).mpr w.property⟩,
    ((continuous_iff_continuousAt.mpr (insert_continuous P u hi)).comp
      continuous_subtypeVal).subtype_mk _⟩

theorem Represents.detects (p : Represents P a) (h : P.IsUnitaryFlat) (r : Radial A)
    (t : Trivializes P u m) (hm : 0 < m) (hi : x ∈ P.U i)
    (g : Kazama.Space (powerImage A hm)) :
    (values P A (t.pull hm r g)).comp (p.fiber h r u hi) =
      Kazama.values A (powerPull A hm g) := by
  apply ContinuousMap.ext
  intro w
  rw [ContinuousMap.comp_apply,t.pull_eval,powerPull_eval]
  exact congrArg (Kazama.values _ g) (Subtype.ext (t.insert hi w.val))

theorem Represents.embedding [Nonempty X] (p : Represents P a)
    (h : P.IsUnitaryFlat) (r : Radial A) (t : Trivializes P u m) (hm : 0 < m) :
    let _ := compactOpen P A
    IsEmbedding (t.pull hm r) := by
  let _ := compactOpen P A
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨i,hi⟩ := P.cover x
  let e := (ContinuousMap.compCLM ℂ ℂ (p.fiber h r u hi))
  have k : Continuous (values P A) := continuous_induced_dom
  apply IsEmbedding.of_comp (t.pull_continuous hm r) (e.continuous.comp k)
  have d : (e ∘ values P A) ∘ (t.pull hm r) =
      (fun g => Kazama.values A (powerPull A hm g)) :=
    funext (p.detects h r t hm hi)
  rw [d]
  exact composition_embedding _ _

end ANNS.ChapterIII.FiberExpansion.Line
