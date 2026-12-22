module

public import ANNS.ChapterIII.FiberLineSection

/-! # ANNS III.2.205. The holomorphic power function on the whole line and its restrictions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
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
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {m : ℕ}

def index (x : X) : P.I := (P.cover x).choose

theorem index_mem (x : X) : x ∈ P.U (index P x) := (P.cover x).choose_spec

def power (m : ℕ) (z : Total V) := coord P u (index P z.proj) z ^ m

def Trivializes (m : ℕ) : Prop :=
  ∀ i (z : Total V), z.proj ∈ P.U i → power P u m z = coord P u i z ^ m

variable {P u}

theorem Represents.trivializes [T2Space X] [SecondCountableTopology X] (p : Represents P a) (h : P.IsUnitaryFlat)
    (q : Normalized (adjust a u) m) : Trivializes P u m := by
  intro i y hi
  rw [power,p.overlap u h (index_mem P y.proj) hi,mul_pow,
    q _ _ _ (index_mem P y.proj) hi,one_mul]

theorem Trivializes.good (t : Trivializes P u m) (z : Total V) :
    P.total.Good (power P u m) z := by
  obtain ⟨j,hj⟩ := P.cover z.proj
  have g := coord_good P u (z := z) (i := j) hj
  have d : P.total.Good (fun y => coord P u j y ^ m) z := AnalyticAt.pow g m
  apply d.congr
  filter_upwards [(P.projection z).1.eventually ((P.U j).isOpen.eventually_mem hj)] with y hy
  exact (t j y hy).symm

theorem Trivializes.insert (t : Trivializes P u m) (hi : x ∈ P.U i) (w : ℂ) :
    power P u m (Line.insert P u i x w) = w^m := by
  rw [t i _ hi,coord_insert P u hi]

theorem Trivializes.maps (t : Trivializes P u m) (hm : 0 < m) (r : Radial A) :
    MapsTo (power P u m) (domain P A) (powerImage A hm) := by
  rintro y ⟨k,hk,hy⟩
  rw [t k y hk]
  apply power_mem
  rw [coord_zero] at hy
  exact r.circular (by rw [norm_inv,phaseOf,point_norm,inv_one]) _ hy

def Trivializes.map (t : Trivializes P u m) (hm : 0 < m) (r : Radial A) :
    C(↥(domain P A),↥(powerImage A hm)) :=
  ⟨fun z => ⟨power P u m z.val,t.maps hm r z.property⟩,
    ((continuous_iff_continuousAt.mpr (fun z => (t.good z).continuousAt)).comp
      continuous_subtypeVal).subtype_mk _⟩

theorem Trivializes.composition (t : Trivializes P u m) (hm : 0 < m) (r : Radial A)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (powerImage A hm)) (y : Total V) (hy : y ∈ domain P A) :
    P.total.Good (g ∘ power P u m) y := by
  let a := P.total.chart y
  have e : AnalyticAt ℂ g ((power P u m ∘ a.e.symm) (a.e y)) := by
    rw [comp_apply,a.e.left_inv (P.total.mem y)]
    exact hg _ (t.maps hm r hy)
  exact e.comp (t.good y)

end ANNS.ChapterIII.FiberExpansion.Line

