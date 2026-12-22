module

public import ANNS.ChapterIII.CupConeRegions

/-! # Subdivide any one oriented decomposition to arbitrary open covers -/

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
namespace GeometricIteration
open SubdivisionUniversal
open Matrix
open scoped Matrix
variable {p : ℕ}

private theorem distribute {D J : Type} [AddCommGroup D] [Fintype J]
    (a : ℤ) (w : J → ℤ) (x : J → D) :
    a • (∑ j,w j • x j) = ∑ j,(a*w j) • x j := by
  simp only [Finset.smul_sum,smul_smul]

def nextTuple (L : Tiling p) (t : Fin (p+2) × L.J) : Tuple (p+1) :=
  cone t.1 (L.v t.2)

def nextSign (L : Tiling p) (t : Fin (p+2) × L.J) : ℤ :=
  (-1)^t.1.val * L.w t.2

theorem next_expand (L : Tiling p) :
    VertexTuples.subdivision (Vertex.{0} (p+1)) (center (p+1)) (p+1) (universal (p+1)) =
      chain (X := VertexTuples.simplicial (Vertex.{0} (p+1))) (nextTuple L) (nextSign L) := by
  rw [universal,VertexTuples.subdivision_generator]
  change VertexTuples.cone _ (apex (p+1)) p
    (VertexTuples.subdivision _ _ p (VertexTuples.boundary _ p (universal (p+1)))) = _
  rw [SingularSubdivision.universal_boundary,map_sum,map_sum,chain,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul,universal_face,← VertexTuples.pushforward_subdivision
    (SubdivisionUniversal.face p i) (center p) (center (p+1)) (face_center p i),
    L.expand,chain,map_sum,map_sum]
  refine Eq.trans (congrArg ((-1:ℤ)^i.val • ·) (Finset.sum_congr rfl ?_))
    (distribute _ L.w (fun j => generator (X:=VertexTuples.simplicial (Vertex.{0} (p+1)))
      (nextTuple L (i,j))))
  intro j _
  rw [map_zsmul,map_zsmul]
  apply congrArg (L.w j • ·)
  change VertexTuples.cone _ _ _ (SimplicialChains.pushforward _ _
    (SimplicialChains.generator (VertexTuples.simplicial (Vertex.{0} p)) (L.v j))) = _
  rw [SimplicialChains.pushforward_generator,VertexTuples.map_apply,VertexTuples.cone_generator]
  rfl

def nextTiling (L : Tiling p) : Tiling (p+1) where
  J := Fin (p+2) × L.J
  v := nextTuple L
  w := nextSign L
  unit t := by
    rcases neg_one_pow_eq_or ℤ t.1.val with h|h <;>
      rcases L.unit t.2 with e|e <;> simp [nextSign,h,e]
  expand := next_expand L
  inj t := (param_inj _ (right_ne_zero_of_mul (cone_sign t.1 L t.2).ne')).injOn
  inside t := cone_inside _ _
  orient t x _ := by rw [param_det]; exact cone_sign t.1 L t.2
  disj := cone_disjoint L
  total := cone_total L

def zeroTiling : Tiling 0 where
  J := Unit
  v _ := vertices 0
  w _ := 1
  unit _ := Or.inl rfl
  expand := by rw [VertexTuples.subdivision_zero,chain,Fintype.sum_unique,one_zsmul]; rfl
  inj _ := fun _ _ _ _ _ => Subsingleton.elim _ _
  inside _ := fun x hx => (Subsingleton.elim x (param (vertices 0) x)) ▸ hx
  orient _ x _ := by
    have h1 : (1 : ModelSpace 0 →L[ℝ] ModelSpace 0).det = 1 := LinearMap.det_id
    have he : fderiv ℝ (param (vertices 0)) x = 1 := by ext v i; exact i.elim0
    rw [he,h1]
    simp
  disj := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  total := by
    apply le_antisymm
    · exact iUnion_subset fun _ => (param_mem _).image_subset
    · exact fun x hx => mem_iUnion.mpr ⟨(),x,hx,Subsingleton.elim _ _⟩

def tiling (d : ℕ) : Tiling d :=
  Nat.rec (motive := Tiling) zeroTiling (fun _ => nextTiling) d

end GeometricIteration

open ComplexGeometry

/-- One finite smooth oriented decomposition suffices for every open cover. -/
theorem OrientedCells.triangulable {M : TopCat.{0}} [T2Space M] [CompactSpace M]
    {A : Atlas M} {Y : SSet.{0}} {T : Type} [Fintype T] {p : ℕ}
    (R : OrientedCells A p Y T) : Triangulable A p :=
  GeometricIteration.of_tiling (GeometricIteration.tiling p) R

theorem triangulable_iff_exists {M : TopCat.{0}} [T2Space M] [CompactSpace M]
    {A : Atlas M} {p : ℕ} :
    Triangulable A p ↔ ∃ (Y : SSet.{0}) (N : ℕ),Nonempty (OrientedCells A p Y (Fin N)) := by
  constructor
  · intro h
    obtain ⟨Y,N,R,_⟩ := h (fun _ : Unit => ⊤) (by simp)
    exact ⟨Y,N,⟨R⟩⟩
  · rintro ⟨Y,N,⟨R⟩⟩
    exact R.triangulable

end ANNS.ChapterIII.IntersectionCup
