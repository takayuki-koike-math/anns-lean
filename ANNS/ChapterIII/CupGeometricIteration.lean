module

public import ANNS.ChapterIII.CupTopCover
public import ANNS.ChapterIII.CupRecoverIncidence

/-! # From one geometric subdivision step to arbitrary vertex-star covers -/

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

namespace GeometricIteration
open SubcomplexChains
variable {T : Type} [Fintype T]

theorem cell_distinct (R : OrientedCells A p Y T) :
    Injective (fun t => (R.D.ordinary R.charted).app (R.cell t)) := by
  intro i j e
  by_contra h
  obtain ⟨x,hx⟩ := simplex_inside p
  let w := ULift.up (toStandard p ⟨x,interior_subset hx⟩)
  have he := congrArg (fun s : (singular M) _⦋p⦌ => s.down.hom w) e
  change R.D.param (R.cell i) (fromStandard p (toStandard p ⟨x,_⟩)).val =
    R.D.param (R.cell j) (fromStandard p (toStandard p ⟨x,_⟩)).val at he
  rw [fromStandard_toStandard] at he
  exact Set.disjoint_left.mp (R.disjoint h) ⟨x,hx,he⟩ ⟨x,hx,rfl⟩

theorem detect (S : Y.Subcomplex) (σ : T → Y _⦋p⦌) (o : T → ℤ)
    (hi : Injective σ) (hu : ∀ t,o t = 1 ∨ o t = -1) (h : chain σ o ∈ chains S p) :
    ∀ t,σ t ∈ S.obj _ := by
  intro t
  by_contra hn
  let a : Cochain Y ℤ p := fun s => if s = σ t then 1 else 0
  let v := (functionEquiv Y ℤ p).symm a
  have hv : chains S p ≤ v.ker := by
    rw [← SimplicialChains.supported_subcomplex]
    apply SimplicialChains.supported_le
    intro s hs
    have he : s ≠ σ t := fun e => hn (e ▸ hs)
    change (functionEquiv Y ℤ p).symm a (generator s) = 0
    rw [generator,functionEquiv_symm_generator]
    exact ite_eq_right he
  have hz : valueAt ℤ (chain σ o) a = 0 := hv h
  rw [valueAt_chain,Finset.sum_eq_single t] at hz
  · have : o t = 0 := by simpa [a,zsmul_eq_mul] using hz
    rcases hu t with ht|ht <;> omega
  · intro i _ hne
    simp [a,show σ i ≠ σ t from fun e => hne (hi e)]
  · simp

theorem top_fits {I : Type} (B : I → Opens M) (R : OrientedCells A p Y T)
    (h : R.singularChain ∈ chains (SmallSingular.cover M (fun i => (B i : Set M))) p) :
    ∀ t,∃ i,Fits (R.D.param (R.cell t)) (B i) := by
  intro t
  have hh := detect _ _ R.o (cell_distinct R) R.unit h t
  obtain ⟨i,hi⟩ := (SmallSingular.mem_cover_iff M (fun i => (B i : Set M)) _ _).mp hh
  refine ⟨i,fun x hx => ?_⟩
  have hx' := hi (ULift.up (toStandard p ⟨x,hx⟩))
  change R.D.param (R.cell t) (fromStandard p (toStandard p ⟨x,hx⟩)).val ∈ B i at hx'
  rwa [fromStandard_toStandard] at hx'

/-- A *single* geometric refinement operation suffices. The size estimate and
the passage from chain support to vertex stars are both consequences. -/
theorem of_step [T2Space M] [CompactSpace M] {N : ℕ}
    (R : OrientedCells A p Y (Fin N))
    (step : ∀ {X : SSet.{0}} {k : ℕ} (P : OrientedCells A p X (Fin k)),
      ∃ (Z : SSet.{0}) (m : ℕ) (Q : OrientedCells A p Z (Fin m)),
        Q.singularChain = SingularSubdivision.subdivision M p P.singularChain) :
    Triangulable A p := by
  apply triangulable_iff_finite_top.mpr
  intro I _ B hB
  have hc (x : M) : ∃ i,x ∈ B i := Opens.mem_iSup.mp (by rw [hB]; trivial)
  obtain ⟨r,hr⟩ := SingularSubdivision.eventually_small M (fun i => (B i : Set M))
    (fun i => (B i).isOpen) hc p R.singularChain
  have he (l : ℕ) : ∃ (Z : SSet.{0}) (m : ℕ) (Q : OrientedCells A p Z (Fin m)),
      Q.singularChain = ((SingularSubdivision.subdivision M p)^l) R.singularChain := by
    induction l with
    | zero => exact ⟨_,_,R,by rw [pow_zero,one_apply_eq_self]⟩
    | succ l ih =>
      obtain ⟨_,_,P,hP⟩ := ih
      obtain ⟨Z,m,Q,hQ⟩ := step P
      exact ⟨Z,m,Q,by rw [hQ,hP,pow_succ',mul_apply_eq_comp]⟩
  obtain ⟨Z,m,Q,hQ⟩ := he r
  rw [← hQ] at hr
  exact ⟨Z,m,Q,top_fits B Q hr⟩

end GeometricIteration
end ANNS.ChapterIII.IntersectionCup
