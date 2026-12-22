module

public import ANNS.ChapterIII.AdjunctionGradient

/-! # ANNS III.2.145 and Exercise III.3(i). First derivatives of a holomorphic line section at its zero locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

open Atlas
variable (L : HolBundle.Object A 1) {i j : L.data.I} {x : X}

def factor (i j : L.data.I) (x : X) : ℂ :=
  (L.data.transition i j x).val 0 0

def component (s : ∀ x,L.V x) (i : L.data.I) (x : X) : ℂ :=
  L.data.read i x (s x) 0

theorem factor_basis (hi : x ∈ L.data.U i) (hj : x ∈ L.data.U j) :
    factor L i j x = L.data.read i x (L.data.write j x (Pi.single 0 1)) 0 := by
  have e := congrFun (L.data.transition_apply hi hj (Pi.single 0 1)) 0
  simpa [factor,Matrix.mulVec,dotProduct] using e

theorem component_good (s : ∀ x,L.V x) (hs : L.data.Good s x) (hi : x ∈ L.data.U i) :
    A.Good (component L s i) x :=
  good_pi.mp ((L.data.good_iff hi).mp hs) 0

theorem factor_good (hi : x ∈ L.data.U i) (hj : x ∈ L.data.U j) :
    A.Good (factor L i j) x := by
  have he := component_good L _ (L.data.good_write hj (good_const (Pi.single 0 1))) hi
  exact he.congr (((L.data.U i).isOpen.eventually_mem hi).and
    ((L.data.U j).isOpen.eventually_mem hj) |>.mono fun _ h => (factor_basis L h.1 h.2).symm)

theorem component_change (s : ∀ x,L.V x) (hi : x ∈ L.data.U i) (hj : x ∈ L.data.U j) :
    component L s i x = factor L i j x * component L s j x := by
  have e := congrFun (L.data.transition_apply hi hj (L.data.read j x (s x))) 0
  rw [L.data.write_read hj] at e
  simpa [factor,component,Matrix.mulVec,dotProduct] using e.symm

def normalForm (a : A.Pure 2) (s : ∀ x,L.V x) (q : X) (i : L.data.I) :=
  grad a q (component L s i)

variable {L} (a : A.Pure 2) (s : ∀ x,L.V x) {q q' : X}

theorem normal_change (hs : L.data.Good s x) (hz : s x = 0)
    (hi : x ∈ L.data.U i) (hj : x ∈ L.data.U j)
    (e : x ∈ (a.coord q).source) (e' : x ∈ (a.coord q').source) (v : H 2) :
    normalForm L a s q i x v = factor L i j x *
      normalForm L a s q' j x (a.velocity q q' x v) := by
  have hg := component_good L s hs hj
  have he : component L s i =ᶠ[𝓝 x] factor L i j * component L s j :=
    (((L.data.U i).isOpen.eventually_mem hi).and ((L.data.U j).isOpen.eventually_mem hj)).mono
      fun _ h => component_change L s h.1 h.2
  have h₀ : component L s j x = 0 := by rw [component,hz,map_zero];rfl
  rw [normalForm,normalForm,grad_product a hg (factor_good L hi hj) h₀ he e,
    smul_apply,smul_eq_mul,grad_change a hg e e']

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction