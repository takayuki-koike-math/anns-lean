module

public import ANNS.ChapterIII.CupGeometricIteration

/-! # Reduction to one affine computation on the model simplex -/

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
open ChartedSubdivision SubdivisionUniversal

abbrev Tuple (p : ℕ) := Fin (p+1) → Vertex.{0} p

def param (v : Tuple p) := affineMap (fun i => fromStandard p (v i).down)

theorem param_smooth (v : Tuple p) : ContDiff ℝ ∞ (param v) := affineMap_smooth _
theorem param_mem (v : Tuple p) : MapsTo (param v) (simplex p) (simplex p) :=
  fun _ h => affineMap_mem _ h

/-- Data solely about one standard real simplex. There is no atlas, cover,
face pairing, or iteration in these conditions. -/
structure Tiling (p : ℕ) where
  J : Type
  [finite : Fintype J]
  v : J → Tuple p
  w : J → ℤ
  unit : ∀ t,w t = 1 ∨ w t = -1
  expand : VertexTuples.subdivision (Vertex.{0} p) (center p) p (universal p) =
    chain (X := VertexTuples.simplicial (Vertex.{0} p)) v w
  inj : ∀ j,InjOn (param (v j)) (simplex p)
  inside : ∀ j,MapsTo (param (v j)) (interior (simplex p)) (interior (simplex p))
  orient : ∀ j,∀ x ∈ interior (simplex p),
    0 < (w j : ℝ) * (fderiv ℝ (param (v j)) x).det
  disj : Pairwise fun i j => Disjoint (param (v i) '' interior (simplex p))
    (param (v j) '' interior (simplex p))
  total : (⋃ i,param (v i) '' simplex p) = simplex p

attribute [instance] Tiling.finite

variable (L : Tiling p) {T : Type} [Fintype T] (R : OrientedCells A p Y T)

theorem oriented_comp {σ : ModelSpace p → H n} {o : ℤ} {U : Opens (H n)}
    (ho : Oriented σ o) (hs : Near σ U) (j : L.J) :
    Oriented (σ ∘ param (L.v j)) (o * L.w j) := by
  obtain ⟨rfl,h⟩ := ho
  refine ⟨rfl,fun x hx => ?_⟩
  let f := param (L.v j)
  have hd := (coord_hasDeriv hs (interior_subset (L.inside j hx))).differentiableAt
  have hf := (param_smooth (L.v j)).differentiable (by simp) x
  change 0 < ((o * L.w j : ℤ) : ℝ) * (fderiv ℝ (coordinateMap σ ∘ f) x).det
  rw [Int.cast_mul,fderiv_comp x hd hf]
  change 0 < _ * (LinearMap.det ((fderiv ℝ (coordinateMap σ) (f x)).toLinearMap.comp
    (fderiv ℝ f x).toLinearMap))
  rw [LinearMap.det_comp,mul_mul_mul_comm]
  exact mul_pos (h _ (L.inside j hx)) (L.orient j _ hx)

def tile (t : T × L.J) : (Space A) _⦋p⦌ :=
  ⟨(evaluation M ((R.D.ordinary R.charted).app (R.cell t.1))).app (Opposite.op ⦋p⦌) (L.v t.2),
    affine_mem (lift_mem R.D R.charted _) _⟩

def weight (t : T × L.J) : ℤ := R.o t.1 * L.w t.2

theorem unit_weight (t : T × L.J) : weight L R t = 1 ∨ weight L R t = -1 := by
  rcases R.unit t.1 with h|h <;> rcases L.unit t.2 with e|e <;> simp [weight,h,e]

theorem tile_eq (t : T × L.J) :
    EqOn ((diagram A).param (tile L R t)) (R.D.param (R.cell t.1) ∘ param (L.v t.2))
      (simplex p) := by
  intro x hx
  refine (param_eq _ ⟨x,hx⟩).trans ?_
  change ((evaluation M ((R.D.ordinary R.charted).app (R.cell t.1))).app
    (Opposite.op ⦋p⦌) (L.v t.2)).down.hom _ = _
  rw [evaluation_apply,Diagram.ordinary_apply,Function.comp_apply,param,
    affineMap_standard _ (show simplex p from ⟨x,hx⟩)]
  simp only [toStandard_fromStandard]

private theorem distribute {D J : Type} [AddCommGroup D] [Fintype J]
    (a : ℤ) (w : J → ℤ) (x : J → D) :
    a • (∑ j,w j • x j) = ∑ j,(a*w j) • x j := by
  simp only [Finset.smul_sum,smul_smul]

theorem step_chain :
    chain (fun t => (tile L R t).val) (weight L R) =
      SingularSubdivision.subdivision M p R.singularChain := by
  rw [chain,Fintype.sum_prod_type,OrientedCells.singularChain,chain,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_zsmul]
  let s := (R.D.ordinary R.charted).app (R.cell t)
  change _ = R.o t • SingularSubdivision.subdivision M p (SimplicialChains.generator _ s)
  rw [SingularSubdivision.subdivision_generator,L.expand,chain,map_sum]
  have H (j : L.J) : SimplicialChains.pushforward (evaluation M s) p
      (L.w j • generator (X:=VertexTuples.simplicial (Vertex.{0} p)) (L.v j)) =
        L.w j • generator (tile L R (t,j)).val := by
    rw [map_zsmul]
    exact congrArg (L.w j • ·)
      (SimplicialChains.pushforward_generator (evaluation M s) p (L.v j))
  rw [Finset.sum_congr rfl (fun j _ => H j)]
  exact (distribute (R.o t) L.w (fun j => generator (tile L R (t,j)).val)).symm

variable {k : ℕ} (e : Fin k ≃ T × L.J)

theorem reindex_chain :
    chain (fun i => (tile L R (e i)).val) (weight L R ∘ e) =
      SingularSubdivision.subdivision M p R.singularChain := by
  rw [← step_chain L R]
  exact Equiv.sum_comp e (fun t => weight L R t • generator (tile L R t).val)

def refineOnce : OrientedCells A p (Space A) (Fin k) where
  D := diagram A
  charted := charted_diagram A
  cell := tile L R ∘ e
  o := weight L R ∘ e
  unit i := unit_weight L R (e i)
  incidence := by
    let u : FaceMap (Space A) (singular M) := ⟨fun s => s.val,fun _ _ => rfl⟩
    apply Pairable.reflect u (fun _ _ _ h => Subtype.ext h)
    apply (pairable_iff_closed _ _ (fun i => unit_weight L R (e i))).mpr
    change NoBoundary (chain (fun i => (tile L R (e i)).val) (weight L R ∘ e))
    rw [reindex_chain]
    intro q eq
    subst p
    rw [SingularSubdivision.subdivision_boundary,R.singularClosed q rfl,map_zero]
  injective i := by
    intro x hx y hy he
    rw [Function.comp_apply,tile_eq L R _ hx,tile_eq L R _ hy] at he
    exact L.inj _ hx hy (R.injective _ (param_mem _ hx) (param_mem _ hy) he)
  oriented i := by
    obtain ⟨a,ha,ho⟩ := R.oriented (e i).1
    refine ⟨a,?_,(oriented_comp L ho ((R.D.smooth _).display a ha) (e i).2).congr ?_⟩
    · intro x hx
      rw [Function.comp_apply,tile_eq L R _ hx]
      exact ha (param_mem _ hx)
    · exact fun _ hx => congrArg a.e (tile_eq L R (e i) hx).symm
  disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    simp only [Function.comp_apply] at he
    rw [tile_eq L R _ (interior_subset hx),tile_eq L R _ (interior_subset hy)] at he
    by_cases h : (e i).1 = (e j).1
    · have hn : (e i).2 ≠ (e j).2 := fun eq => hij (e.injective (Prod.ext h eq))
      simp only [Function.comp_apply,h] at he
      have hz := R.injective (e j).1 (param_mem _ (interior_subset hy))
        (param_mem _ (interior_subset hx)) he
      exact Set.disjoint_left.mp (L.disj hn) ⟨x,hx,rfl⟩ ⟨y,hy,hz⟩
    · exact Set.disjoint_left.mp (R.disjoint h) ⟨_,L.inside _ hx,rfl⟩ ⟨_,L.inside _ hy,he⟩
  total := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨t,y,hy,rfl⟩ := mem_iUnion.mp (show x ∈ ⋃ i,R.D.param (R.cell i) '' simplex p by
      rw [R.total]; trivial)
    rw [← L.total] at hy
    obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨e.symm (t,j),z,hz,?_⟩
    rw [Function.comp_apply,e.apply_symm_apply]
    exact tile_eq L R (t,j) hz

theorem refineOnce_chain :
    (refineOnce L R e).singularChain = SingularSubdivision.subdivision M p R.singularChain := by
  rw [← reindex_chain L R e]
  apply congrArg (fun f => chain f (weight L R ∘ e))
  funext i
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  exact fun x => ((realize (tile L R (e i))).choose_spec.2.2 x).symm

include L R in
theorem of_tiling [T2Space M] [CompactSpace M] : Triangulable A p := by
  let g := (Fintype.equivFin (T × L.J)).symm
  apply of_step (refineOnce L R g)
  intro X k P
  let f := (Fintype.equivFin (Fin k × L.J)).symm
  exact ⟨_,_,refineOnce L P f,refineOnce_chain L P f⟩

end GeometricIteration
end ANNS.ChapterIII.IntersectionCup
