module

public import ANNS.ChapterIII.CupFixedPairing
public import ANNS.ChapterIII.KodairaDiscrete

/-! # Existence of arbitrary fine oriented cells in dimension zero -/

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

namespace PointCells

def points (M : TopCat.{0}) : SSet.{0} := (Functor.const _).obj (M : Type)

def diagram (A : Atlas M) : Diagram A (points M) where
  param s _ := s
  smooth s := by
    intro a _ ha
    have hx : (s : M) ∈ a.e.source := ha (SimplexCurrents.vertex _ 0).property
    exact ⟨univ,isOpen_univ,subset_univ _,contDiffOn_const,fun _ _ => a.e.map_source hx⟩
  faces _ _ := fun _ _ => rfl

theorem charted (A : Atlas M) : (diagram A).Charted := by
  intro p x
  obtain ⟨a,ha⟩ := (line A).displays_cover x
  exact ⟨a,fun _ _ => ha⟩

theorem oriented_zero (hn : n = 0) (σ : ModelSpace 0 → H n) : Oriented σ 1 := by
  subst n
  refine ⟨rfl,fun x _ => ?_⟩
  change 0 < ((1 : ℤ) : ℝ) * jac σ x
  unfold jac
  have he : fderiv ℝ (coordinateMap σ) x = 1 := by
    ext v i
    exact i.elim0
  have h1 : (1 : (Fin (0*2) → ℝ) →L[ℝ] (Fin (0*2) → ℝ)).det = 1 :=
    LinearMap.det_id
  rw [he,h1]
  simp

def cells (b : A.Pure 0) {N : ℕ} (e : Fin N ≃ M) : OrientedCells A 0 (points M) (Fin N) where
  D := diagram A
  charted := charted A
  cell i := e i
  o _ := 1
  unit _ := Or.inl rfl
  incidence := by intro q h; omega
  injective _ := fun _ _ _ _ _ => Subsingleton.elim _ _
  oriented i := by
    obtain ⟨a,ha⟩ := (line A).displays_cover (e i)
    have hn : a.dim = 0 := (Atlas.dim_eq a.admitted (a.source ha)).symm.trans (b _)
    exact ⟨a,fun _ _ => ha,oriented_zero hn _⟩
  disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨y,_,rfl⟩ ⟨z,_,hz⟩
    exact hij (e.injective hz.symm)
  total := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨e.symm x,_,(SimplexCurrents.vertex 0 0).property,e.apply_symm_apply x⟩

end PointCells

/-- The actual input, including all degeneracies and arbitrary vertex labels,
is a theorem for compact complex manifolds of pure dimension zero. -/
theorem triangulable_zero [CompactSpace M] (b : A.Pure 0) : Triangulable A 0 := by
  let _ := KodairaEmbedding.discrete_of_pure b
  let _ : Finite M := finite_of_compact_of_discrete
  let _ : Fintype M := Fintype.ofFinite M
  intro I B hB
  have hc (x : M) : ∃ i,x ∈ B i := Opens.mem_iSup.mp (by rw [hB]; trivial)
  choose l hl using hc
  exact ⟨_,_,PointCells.cells b (Fintype.equivFin M).symm,l,fun s _ _ _ => hl s⟩

end ANNS.ChapterIII.IntersectionCup
