module

public import ANNS.ChapterIII.SliceDivision
public import ANNS.ChapterIII.SubmanifoldMaps
public import ANNS.ChapterIII.AtlasPluriharmonicSplit
public import ANNS.ChapterIII.PluriharmonicUniqueness

/-! # ANNS V.4.8. Adapted coordinates and the holomorphic base projection -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.NormalJet

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {n m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}

/-- Adapted windows of codimension one, with convex center coordinates.
Only the germs of the ambient patches along these windows will be used. -/
structure Patches (A : Atlas X) (S : Set X) (J : Type) (n : ℕ) where
  point : J → S
  frame : ∀ i, Slice.Frame A (point i) n 1
  U : J → Opens S
  cover : iSup U = ⊤
  inside : ∀ i, (U i : Set S) ⊆ (frame i).chart.source
  convex : ∀ i, Convex ℝ (coordsOn (frame i).inner (U i))

variable (B : IsSubmanifold A S) (P : Patches A S J n)

namespace Patches

def w (i : J) (x : X) := Slice.last n 1 ((P.frame i).e x) 0

def proj (i : J) (x : X) : S :=
  (P.frame i).chart.symm (Slice.first n 1 ((P.frame i).e x))

theorem zero (hi : z ∈ P.U i) : P.w i z.val = 0 :=
  congrFun (((P.frame i).locus z.val (P.inside i hi)).mp z.property) 0

theorem here (hi : z ∈ P.U i) : P.proj i z.val = z :=
  (P.frame i).chart.left_inv (P.inside i hi)

theorem good_w (hi : z ∈ P.U i) : A.Good (P.w i) z.val :=
  good_pi.mp ((good_chart (P.frame i).admitted (P.inside i hi)).postcomp
    ((Slice.last n 1).analyticAt _)) 0

theorem cont (hi : z ∈ P.U i) : ContinuousAt (P.proj i) z.val := by
  let a := P.frame i
  have h : ContinuousAt a.chart.symm (Slice.first n 1 (a.e z.val)) :=
    a.chart.symm.continuousAt (a.chart.map_source (P.inside i hi))
  exact h.comp (f := (Slice.first n 1) ∘ a.e)
    (show ContinuousAt ((Slice.first n 1) ∘ a.e) z.val from
      (Slice.first n 1).continuous.continuousAt.comp (a.e.continuousAt (P.inside i hi)))

theorem regular (hi : z ∈ P.U i) : A.RegularAt B.atlas (P.proj i) z.val := by
  let a := P.frame i
  have hs : P.proj i z.val ∈ a.chart.source := (P.here hi).symm ▸ P.inside i hi
  apply (coordinates a.admitted (B.admits a) (P.inside i hi) hs).mpr
  refine ⟨P.cont hi,?_⟩
  apply ((Slice.first n 1).analyticAt (a.e z.val)).congr
  have ht : Slice.first n 1 (a.e z.val) ∈ a.chart.target := a.chart.map_source (P.inside i hi)
  filter_upwards [a.e.open_target.eventually_mem (a.e.map_source (P.inside i hi)),
    (Slice.first n 1).continuous.continuousAt.eventually (a.chart.open_target.eventually_mem ht)]
    with y hy hu
  change Slice.first n 1 y = a.chart (a.chart.symm (Slice.first n 1 (a.e (a.e.symm y))))
  rw [a.e.right_inv hy,a.chart.right_inv hu]

theorem lift_good (hi : z ∈ P.U i) {f : S → ℂ} (h : B.atlas.Good f z) :
    A.Good (f ∘ P.proj i) z.val := by
  apply Good.comp _ (P.regular B hi)
  rwa [P.here hi]

theorem split (i : J) {f : S → ℂ} (h : B.atlas.PluriharmonicOn f (P.U i)) :
    B.atlas.SplitOn f (P.U i) := by
  let a := P.frame i
  have he := B.admits a
  obtain ⟨p,q,hp,hq,hf⟩ :=
    (pluri_chart_on he h).splits (open_coords a.inner (P.U i).isOpen) (P.convex i)
  refine ⟨p ∘ a.chart,q ∘ a.chart,?_,?_,?_⟩
  · exact fun _ hz => good_back he (P.inside i hz) (hp _ (mem_coords (P.inside i hz) hz))
  · exact fun _ hz => good_back he (P.inside i hz) (v := fun y => conj (q y))
      (hq _ (mem_coords (P.inside i hz) hz))
  intro y hy
  have e := hf (mem_coords (P.inside i hy) hy)
  change f (a.chart.symm (a.chart y)) = _ at e
  rw [a.chart.left_inv (P.inside i hy)] at e
  exact e

end Patches

end ANNS.ChapterIII.NormalJet
