module

public import ANNS.ChapterIII.CupLocalParameters

/-! # The geometric input reduces to top cells and finite covers -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext

variable {K : Type} {f : K → Factor A} {X : SSet.{0}}

theorem Pairable.reflect {T : Type} {σ : T → Y _⦋p⦌} {o : T → ℤ} (j : FaceMap Y X)
    (hj : ∀ k,Injective (j.app (p:=k))) (h : Pairable (fun t => j.app (σ t)) o) :
    Pairable σ o := by
  intro q e
  subst p
  obtain ⟨P⟩ := h q rfl
  refine ⟨⟨P.mate,P.twice,?_,P.opposite,P.unit⟩⟩
  intro t
  apply hj q
  unfold side
  rw [j.face,j.face]
  exact P.same t

namespace ChartedSubdivision
variable {T : Type} [Fintype T] {I : Type} (R : OrientedCells A p Y T)
    (U : I → Set M) (hu : ∀ i, ∃ j, MapsTo (R.D.param (R.cell i)) (simplex p) (U j))

def smallCell (i : T) : (small A U : SSet) _⦋p⦌ := by
  refine ⟨(lift R.D R.charted).app (R.cell i),?_⟩
  obtain ⟨j,hj⟩ := hu i
  exact (SmallSingular.mem_cover_iff M U _ ((R.D.ordinary R.charted).app (R.cell i))).mpr
    ⟨j,fun x => hj (fromStandard p x.down).property⟩

def forget (A : Atlas M) (U : I → Set M) : FaceMap (small A U : SSet) (singular M) where
  app s := s.val.val
  face _ _ := rfl

theorem smallCell_eq (i : T) :
    EqOn ((restricted A U).param (smallCell R U hu i)) (R.D.param (R.cell i)) (simplex p) :=
  lift_eq R.D R.charted (R.cell i)

/-- Replace the ambient simplicial set by small charted singular simplices.
Top maps agree on the closed simplex. The original involution still works. -/
def rebuild : OrientedCells A p (small A U : SSet) T where
  D := restricted A U
  charted := restricted_charted A U
  cell := smallCell R U hu
  o := R.o
  unit := R.unit
  incidence := Pairable.reflect (forget A U)
    (fun _ _ _ e => Subtype.ext (Subtype.ext e))
    (map_pairable R.incidence (R.D.ordinary R.charted))
  injective i := by
    intro x hx y hy e
    rw [smallCell_eq R U hu i hx,smallCell_eq R U hu i hy] at e
    exact R.injective i hx hy e
  oriented i := by
    obtain ⟨a,ha,ho⟩ := R.oriented i
    refine ⟨a,?_,ho.congr (fun _ hx => congrArg a.e (smallCell_eq R U hu i hx).symm)⟩
    intro x hx
    rw [smallCell_eq R U hu i hx]
    exact ha hx
  disjoint := by
    intro i j hij
    rw [((smallCell_eq R U hu i).mono interior_subset).image_eq,
        ((smallCell_eq R U hu j).mono interior_subset).image_eq]
    exact R.disjoint hij
  total := by
    refine Eq.trans ?_ R.total
    exact congrArg iUnion (funext fun i => (smallCell_eq R U hu i).image_eq)

end ChartedSubdivision

/-- Equivalent finite test for the original geometric statement. Only
top-dimensional cells have to lie in cover elements, independently. -/
theorem triangulable_iff_finite_top [T2Space M] [CompactSpace M] :
    Triangulable A p ↔
    ∀ {I : Type} [Finite I] (B : I → Opens M),iSup B = ⊤ →
      ∃ (Y : SSet.{0}) (N : ℕ) (R : OrientedCells A p Y (Fin N)),
        ∀ t,∃ i,Fits (R.D.param (R.cell t)) (B i) := by
  constructor
  · intro h I _ B hb
    obtain ⟨Y,N,R,l,d⟩ := h B hb
    exact ⟨Y,N,R,fun t => ⟨_,d.first (R.cell t)⟩⟩
  · intro h I B hb
    obtain ⟨V,l,ho,hc,d⟩ := ChartedSubdivision.subordinate A B hb
    have cov : (univ : Set M) ⊆ ⋃ i,V i := fun x _ => mem_iUnion.mpr (hc x)
    obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover V ho cov
    let C : F → Opens M := fun i => ⟨V i.val,ho _⟩
    have hh : iSup C = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hF (mem_univ x))
      exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,he⟩
    obtain ⟨Y,N,R,hr⟩ := h C hh
    have hu (t : Fin N) : ∃ i, MapsTo (R.D.param (R.cell t)) (simplex p) (V i) := by
      obtain ⟨i,e⟩ := hr t
      exact ⟨i.val,e⟩
    exact ⟨_,N,ChartedSubdivision.rebuild R V hu,l,d⟩

end ANNS.ChapterIII.IntersectionCup
