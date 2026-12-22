module

public import ANNS.ChapterIII.CupLocalParameters

/-! # A positive top simplex inside an arbitrary neighborhood -/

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
open ComplexGeometry.ChernProduct ComplexGeometry.Atlas.Paired
open Dolbeault.ScalarForms CurrentDR CurrentDR.Pairing

variable {M : TopCat.{0}} {A : Atlas M} {n : ℕ}

namespace LocalSimplex

/-- Translate a chosen interior point to the desired center, dilating
in the paired real coordinates by a positive scalar. -/
def chartMap (c z : Model n) (t : ℝ) (ht : 0 < t) : Model n ≃ₜ H n where
  toFun y := join n (z + t • (y - c))
  invFun u := t⁻¹ • ((join n).symm u - z) + c
  left_inv y := by simp [inv_smul_smul₀ ht.ne']
  right_inv u := by simp [smul_inv_smul₀ ht.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem chartMap_oriented (c z : Model n) (t : ℝ) (ht : 0 < t) :
    Oriented (chartMap c z t ht) 1 := by
  refine ⟨rfl,fun y _ => ?_⟩
  change 0 < ((1 : ℤ) : ℝ) * jac (chartMap c z t ht) y
  have h : coordinateMap (chartMap c z t ht) = fun u => z + t • (u - c) := by
    funext u
    exact (join n).symm_apply_apply _
  have hd : HasFDerivAt (fun u => z + t • (u - c)) (t • ContinuousLinearMap.id ℝ (Model n)) y :=
    (((hasFDerivAt_id (𝕜:=ℝ) y).sub_const c).const_smul t).const_add z
  rw [Int.cast_one,one_mul,jac,h,hd.fderiv]
  change 0 < LinearMap.det (t • (LinearMap.id : Model n →ₗ[ℝ] Model n))
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
  exact pow_pos ht _

/-- The entire closed simplex, including every face, fits in the display. -/
theorem fit (c z : Model n) (D : Opens (H n)) (hz : join n z ∈ D) :
    ∃ (t : ℝ) (ht : 0 < t), Near (chartMap c z t ht) D := by
  let F : ℝ × Model n → H n := fun p => join n (z + p.1 • (p.2 - c))
  have hF : Continuous F := by unfold F; fun_prop
  have h0 : ({0} : Set ℝ) ×ˢ simplex (n*2) ⊆ F ⁻¹' D := by
    rintro ⟨u,y⟩ ⟨hu,_⟩
    have : u = 0 := hu
    simpa [F,this] using hz
  obtain ⟨U,V,ho,_,hU,hV,h⟩ := generalized_tube_lemma isCompact_singleton
    (simplex_isCompact _) (D.isOpen.preimage hF) h0
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hU (mem_singleton 0)))
  obtain ⟨t,ht,htε⟩ := exists_between hε
  have htU := hεU (show t ∈ Metric.ball 0 ε by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht])
  let g := chartMap c z t ht
  refine ⟨t,ht,g ⁻¹' D,D.isOpen.preimage g.continuous,fun y hy =>
    h (show (t,y) ∈ U ×ˢ V from ⟨htU,hV hy⟩),?_,
    mapsTo_preimage _ _⟩
  apply ContDiff.contDiffOn
  change ContDiff ℝ ∞ (fun y => join n (z + t • (y - c)))
  fun_prop

theorem at_display (a : (line A).Display) (x : M) (hx : x ∈ a.base) :
    ∃ s : ModelSpace (a.dim*2) → M, TopParameters.Signed A s 1 ∧
      InjOn s (simplex (a.dim*2)) ∧ IsOpen (s '' interior (simplex (a.dim*2))) ∧
      x ∈ s '' interior (simplex (a.dim*2)) ∧ s '' simplex (a.dim*2) ⊆ a.base := by
  obtain ⟨c,hc⟩ := GeometricIteration.simplex_inside (a.dim*2)
  let z := (join a.dim).symm (a.e x)
  have hz : join a.dim z ∈ a.domain := by
    rw [show join a.dim z = a.e x from (join a.dim).apply_symm_apply _]
    exact a.to_domain hx
  obtain ⟨t,ht,hg⟩ := fit c z a.domain hz
  let g := chartMap c z t ht
  let s := a.e.symm ∘ g
  have hm : MapsTo g (simplex (a.dim*2)) a.domain := hg.maps
  have hs : MapsTo s (simplex (a.dim*2)) a.base := fun _ h => a.from_domain (hm h)
  have he : EqOn g (a.e ∘ s) (simplex (a.dim*2)) :=
    fun _ h => (a.e.right_inv (hm h).1).symm
  refine ⟨s,⟨a,hs,?_,(chartMap_oriented c z t ht).congr he⟩,?_,?_,?_,hs.image_subset⟩
  · obtain ⟨V,hV,hsub,hf,hdom⟩ := hg
    have heV : EqOn (a.e ∘ s) g V := fun _ h => a.e.right_inv (hdom h).1
    exact ⟨V,hV,hsub,hf.congr heV,fun y hy => by rw [heV hy]; exact hdom hy⟩
  · exact a.e.symm.injOn.comp g.injective.injOn fun _ h => (hm h).1
  · have eq : s '' interior (simplex (a.dim*2)) =
        a.e.source ∩ a.e ⁻¹' (g '' interior (simplex (a.dim*2))) := by
      ext y
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨a.source (hs (interior_subset hu)),u,hu,he (interior_subset hu)⟩
      · rintro ⟨hy,u,hu,hu'⟩
        exact ⟨u,hu,by rw [show s u = a.e.symm (g u) from rfl,hu',a.e.left_inv hy]⟩
    rw [eq]
    exact a.e.isOpen_inter_preimage (g.isOpenMap _ isOpen_interior)
  · refine ⟨c,hc,?_⟩
    change a.e.symm (join a.dim (z + t • (c - c))) = x
    simp only [sub_self,smul_zero,add_zero,z,ContinuousLinearEquiv.apply_symm_apply]
    exact a.e.left_inv (a.source hx)

end LocalSimplex

/-- Positive local simplices form a neighborhood basis, in all dimensions. -/
theorem local_simplex_within (b : A.Pure n) (x : M) {V : Set M} (hV : IsOpen V) (hx : x ∈ V) :
    ∃ s : ModelSpace (2*n) → M, TopParameters.Signed A s 1 ∧
      InjOn s (simplex (2*n)) ∧ IsOpen (s '' interior (simplex (2*n))) ∧
      x ∈ s '' interior (simplex (2*n)) ∧ s '' simplex (2*n) ⊆ V := by
  obtain ⟨a,ha⟩ := (line A).displays_cover x
  let d := a.cut ⟨V,hV⟩
  have hd : x ∈ d.base := ⟨ha,hx⟩
  have hn : d.dim = n := (Atlas.dim_eq d.admitted (d.source hd)).symm.trans (b _)
  rw [show 2*n = d.dim*2 by rw [hn,Nat.mul_comm]]
  obtain ⟨s,hs,hi,ho,he,hsub⟩ := LocalSimplex.at_display d x hd
  exact ⟨s,hs,hi,ho,he,fun _ h => (hsub h).2⟩

theorem local_simplex (b : A.Pure n) (x : M) :
    ∃ (s : ModelSpace (2*n) → M) (o : ℤ) (U : Set M),
      TopParameters.Signed A s o ∧ (o = 1 ∨ o = -1) ∧
      InjOn s (simplex (2*n)) ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ s '' interior (simplex (2*n)) := by
  obtain ⟨s,hs,hi,ho,he,_⟩ := local_simplex_within b x isOpen_univ (mem_univ _)
  exact ⟨s,1,_,hs,Or.inl rfl,hi,ho,he,Subset.rfl⟩

end ANNS.ChapterIII.IntersectionCup
