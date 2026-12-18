module

public import Oka.CoverOpenTranslation
public import Oka.SteinFactorBasis
public import Oka.ThickeningB

/-! Stein intersections in an open subspace and acyclicity for an arbitrary compatible thickening. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω : I → Opens X} {l : List I} {a : I} {n : ℕ}
variable {L H : Opens X} {V W : Opens L} {P Q : Opens X}

theorem stein_inside [T2Space X] (h : SteinOpen A (Open.up L V)) :
    SteinOpen (onOpen A L) V := by
  let e := nested L V
  let ch := nested_chart A L V
  apply ch.stein h
  intro K hK
  let H := onOpen (onOpen A L) V
  have t := IsStein.convex h _ (hK.image e.continuous)
  apply (t.image e.symm.continuous).of_isClosed_subset (H.hull_closed K)
  intro y hy
  exact ⟨e y,hull_maps ch.globals hy,e.symm_apply_apply _⟩

theorem stein_outside [T2Space X] (h : SteinOpen (onOpen A L) V) :
    SteinOpen A (Open.up L V) := by
  let e := (nested L V).symm
  let ch := SteinFactor.chart_inverse (nested_chart A L V)
  apply ch.stein h
  intro K hK
  let H := onOpen A (Open.up L V)
  have t := IsStein.convex h _ (hK.image e.continuous)
  apply (t.image e.symm.continuous).of_isClosed_subset (H.hull_closed K)
  intro y hy
  exact ⟨e y,hull_maps ch.globals hy,e.symm_apply_apply _⟩

theorem acyclic [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (T : Thickening R A) (hM : Coherent R M) (h : SteinOpen A L) :
    Acyclic M L := by
  let _ : LocallyCompactSpace L := L.isOpen.locallyCompactSpace
  intro q hq
  exact (openThick T L).theoremB h (Open.coherent L hM) hq

theorem good_open_cover [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] (T : Thickening R A) (g : Map A B f) (U : Opens Y)
    (hs : ∀ i, SteinOpen A (Ω i)) :
    GoodCover (Open.ring (pre f U) R) (onOpen B U) (Locality.part f U)
      (pieces (pre f U) Ω) l := by
  let _ : LocallyCompactSpace (pre f U) := (pre f U).isOpen.locallyCompactSpace
  intro M V hM hV n t
  apply acyclic (openThick T (pre f U)) hM
  apply stein_inside
  rw [piece_area,eq_pre,area_eq]
  exact (finite_stein _ hs _ (indices_nonempty t)).graph g (stein_outside hV)
end Oka.Grauert.Perfect
