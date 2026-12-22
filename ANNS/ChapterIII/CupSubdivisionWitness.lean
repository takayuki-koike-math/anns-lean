module

public import ANNS.ChapterIII.CupBarycentricTiling
public import ANNS.ChapterIII.CupSmallCycles

/-! # Geometric subdivision with integral homology witnesses -/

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


open ChartedSubdivision GeometricIteration SubcomplexSubdivision
variable {T U : Type} [Fintype T] [Fintype U]

theorem ChartedSubdivision.rebuild_chain {I : Type} (Q : OrientedCells A p Y T)
    (V : I → Set M) (hu : ∀ t,∃ i,MapsTo (Q.D.param (Q.cell t)) (simplex p) (V i)) :
    (rebuild Q V hu).singularChain = Q.singularChain := by
  unfold OrientedCells.singularChain
  apply congrArg (fun f => chain f Q.o)
  funext i
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  exact fun x => smallCell_eq Q V hu i (fromStandard p x.down).property

namespace OrientedCells

variable (R : OrientedCells A p Y T)

theorem value_of_boundary (Q : OrientedCells A p X U)
    (h : ∃ b : Chain (singular M) (p+1),
      ((integerComplex (singular M)).d (p+1) p).hom b = R.singularChain - Q.singularChain) :
    R.fundamentalValue = Q.fundamentalValue := by
  obtain ⟨b,hb⟩ := h
  apply LinearMap.ext
  intro z
  rw [fundamentalValue,fundamentalValue,LinearMap.comp_apply,LinearMap.comp_apply]
  generalize (singIso M p).symm.toLinearMap z = w
  obtain ⟨a,rfl⟩ := (B (singular M) ℤ p).mkQ_surjective w
  exact eq_on_cycles b hb a

/-- The result remembers an original top cell containing each descendant. -/
def Refines (Q : OrientedCells A p X U) : Prop :=
  ∀ i,∃ j,Q.D.param (Q.cell i) '' simplex p ⊆ R.D.param (R.cell j) '' simplex p

theorem refines_once (L : Tiling p) {k : ℕ} (e : Fin k ≃ T × L.J) :
    R.Refines (refineOnce L R e) := by
  intro i
  refine ⟨(e i).1,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,param_mem _ hx,(tile_eq L R (e i) hx).symm⟩

theorem iterated_refinement (r : ℕ) :
    ∃ (m : ℕ) (Q : OrientedCells A p (Space A) (Fin m)), R.Refines Q ∧
      Q.singularChain = ((SingularSubdivision.subdivision M p)^(r+1)) R.singularChain := by
  let L := tiling p
  induction r with
  | zero =>
    let e := (Fintype.equivFin (T × L.J)).symm
    exact ⟨_,refineOnce L R e,refines_once R L e,by rw [refineOnce_chain,pow_one]⟩
  | succ r ih =>
    obtain ⟨m,P,hP,h⟩ := ih
    let e := (Fintype.equivFin (Fin m × L.J)).symm
    refine ⟨_,refineOnce L P e,?_,by rw [refineOnce_chain,pow_succ' _ (r+1),mul_apply_eq_comp,h]⟩
    intro i
    obtain ⟨j,hj⟩ := refines_once P L e i
    obtain ⟨k,hk⟩ := hP j
    exact ⟨k,hj.trans hk⟩

/-- Simultaneous geometric refinement, exact chain computation, bounding
chain, and equality of evaluations for all ordinary integral classes. -/
theorem subordinate_subdivision [T2Space M] [CompactSpace M] {I : Type}
    (B : I → Opens M) (hb : iSup B = ⊤) :
    ∃ (Z : SSet.{0}) (m : ℕ) (Q : OrientedCells A p Z (Fin m)) (l : Z _⦋0⦌ → I) (r : ℕ),
      Q.D.Small B l ∧ R.Refines Q ∧
      Q.singularChain = ((SingularSubdivision.subdivision M p)^r) R.singularChain ∧
      (∃ b : Chain (singular M) (p+1),
        ((integerComplex (singular M)).d (p+1) p).hom b = R.singularChain - Q.singularChain) ∧
      R.fundamentalValue = Q.fundamentalValue := by
  obtain ⟨V,l,ho,hc,d⟩ := subordinate A B hb
  obtain ⟨r,hr⟩ := SingularSubdivision.eventually_small M V ho hc p R.singularChain
  obtain ⟨m,P,hP,h⟩ := R.iterated_refinement r
  have hs := SingularSubdivision.subdivision_preserves M V p hr
  rw [pow_succ',mul_apply_eq_comp] at h
  rw [← h] at hs
  have hu := top_fits (fun i => ⟨V i,ho i⟩) P hs
  let Q := rebuild P V hu
  have he : Q.singularChain = ((SingularSubdivision.subdivision M p)^(r+1)) R.singularChain := by
    rw [pow_succ',mul_apply_eq_comp]
    exact (rebuild_chain P V hu).trans h
  have hh : ∃ b : Chain (singular M) (p+1),
      ((integerComplex (singular M)).d (p+1) p).hom b = R.singularChain - Q.singularChain := by
    let S := SmallSingular.cover M V
    let D := SingularSubdivision.data M V ho hc
    let C := integerComplex (singular M)
    have hh := Subdivision.iteratedHomotopy_boundary (C.sc p).f.hom (C.sc p).g.hom
      (correction S D p) (D.subdivision.f p).hom
      (subdivision_closed S D p) (correction_boundary S D p)
      (r+1) ((noBoundary_iff _).mp R.singularClosed)
    rw [he]
    have H : ∃ a : Chain (singular M) ((ComplexShape.down ℕ).prev p),
        (C.d ((ComplexShape.down ℕ).prev p) p).hom a =
        R.singularChain - ((SingularSubdivision.subdivision M p)^(r+1)) R.singularChain := ⟨_,hh⟩
    rwa [ChainComplex.prev] at H
  refine ⟨_,m,Q,l,r+1,d,?_,he,hh,value_of_boundary R Q hh⟩
  intro i
  obtain ⟨j,hj⟩ := hP i
  exact ⟨j,(smallCell_eq P V hu i).image_eq.subset.trans hj⟩

end OrientedCells
end ANNS.ChapterIII.IntersectionCup
