module

public import ANNS.ChapterIII.AdjunctionDifferential
public import ANNS.ChapterIII.BundleBaseChange

/-! # ANNS III.2.145 and Exercise III.3(i). Holomorphicity of the tangent map into the pullback bundle -/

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

open Atlas BundleSections
variable {n m : ℕ} (L : HolBundle.Object A n) (f : B.Regular A F) {i : L.data.I} {y : Y}

theorem pull_good (hi : F y ∈ L.data.U i) (s : ∀ z, L.V (F z)) :
    (L.data.pullObject f).data.Good s y ↔ B.Good (fun z => L.data.read i (F z) (s z)) y := by
  let D := L.data.display (A.chart (F y)) (A.admits_chart (F y)) (L.data.localFrame i)
  have hD : F y ∈ D.base := ⟨A.mem _,hi⟩
  have e : (fun z => (L.data.baseCoordinates f).read D z (s z)) =ᶠ[𝓝 y]
      fun z => L.data.read i (F z) (s z) :=
    ((f y).1.eventually ((L.data.U i).isOpen.eventually_mem hi)).mono fun z hz =>
      L.data.read_localFrame hz (s z)
  exact ((L.data.baseCoordinates f).good_iff (i:=D) (x:=y) hD).trans
    ⟨fun h => h.congr e,fun h => h.congr e.symm⟩

variable (a : A.Pure n) (b : B.Pure m)

theorem inclusion_holomorphic :
    (TA b).data.IsMap ((TA a).data.pullObject f).data (inclusionMap a b F) := by
  apply ((TA b).data.map_iff ((TA a).data.pullObject f).data).mpr
  apply compatible_of_good
  intro s z hs
  apply (pull_good (TA a) f (i:=F z) (y:=z) (a.mem _) _).mpr
  have ht := ((TA b).data.good_iff (x:=z) (i:=z) (f:=s) (b.mem z)).mp hs
  apply ((mapD_good a b F f (b.mem z) (a.mem (F z))).clm_apply ht).congr
  filter_upwards [(b.coord z).open_source.eventually_mem (b.mem z),
    (f z).1.eventually ((a.coord (F z)).open_source.eventually_mem (a.mem _))] with w hw he
  exact (inclusion_coord a b F f hw he (s w)).symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction