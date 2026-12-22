module

public import ANNS.ChapterIII.WeierstrassHeightTests
public import ANNS.ChapterIII.WeierstrassRealWindow

/-! # Ordered heights, real roots and marked branches over each open simplex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open Set Filter Function Topology ANNS.RootContinuity ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift
open CWBridge FiniteLift

variable {Y I ι : Type} [TopologicalSpace Y] {n d : ℕ}
    {a : Y → Fin n → ℂ} {b : I → Fin d → Y → ℂ} {T : Triangulation Y ι}

/-- Heights include nonreal roots. A graph can belong to the real locus
on one stratum and be outside it on a neighboring stratum. -/
def height (a : Y → Fin n → ℂ) (i : Fin n) (y : Y) : ℝ := heights (a y) i

theorem height_continuous (ha : Continuous a) (i : Fin n) : Continuous (height a i) :=
  (continuous_apply i).comp ((heights_continuous _).comp ha)

omit [TopologicalSpace Y] in
theorem height_at_root {y : Y} {z : ℂ} (hz : (y,z) ∈ locus a) :
    ∃ i, z.re = height a i y := by
  have h := eval_coefficients_zero (byHeight (a y)) z
  rw [coefficients_byHeight] at h
  obtain ⟨i,rfl⟩ := h.mp hz
  exact ⟨i,rfl⟩

theorem branch_height [PreconnectedSpace Y] (ha : Continuous a)
    (ht : ∀ k : Fin (n*n+1), ∀ y z, pairTest a k y = 0 ↔ pairTest a k z = 0)
    (u : Y → ℝ) (hu : Continuous u) (hm : ∀ x, ∃ j, u x = height a j x)
    (i : Fin n) (x z : Y) (hx : u x = height a i x) : u z = height a i z := by
  have ho : IsOpen {y | u y = height a i y} := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hn : ∀ᶠ w in 𝓝 y, ∀ j, u w = height a j w → u y = height a j y := by
      apply eventually_all.mpr
      intro j
      by_cases he : u y = height a j y
      · exact Eventually.of_forall fun _ _ => he
      filter_upwards [(isClosed_eq hu (height_continuous ha j)).isOpen_compl.mem_nhds he] with w hw
      exact fun h => (hw h).elim
    filter_upwards [hn] with w hw
    obtain ⟨j,hj⟩ := hm w
    exact hj.trans (height_eq ha ht j i y w ((hw _ hj).symm.trans hy))
  exact (IsClopen.eq_univ ⟨isClosed_eq hu (height_continuous ha i),ho⟩ ⟨x,hx⟩).ge (mem_univ z)

structure HeightData (a : Y → Fin n → ℂ) (b : I → Fin d → Y → ℂ) (T : Triangulation Y ι) : Prop where
  counts : Stratifies a b T
  collisions : ∀ i j, OnFaces T {y | height a i y = height a j y}
  onRoot : ∀ i, OnFaces T {y | (y,(height a i y : ℂ)) ∈ locus a}
  onCut : ∀ i j, OnFaces T {y | (y,(height a i y : ℂ)) ∈ locus a ∧
    cutValue b j y (height a i y : ℂ) = 0}

variable [T2Space Y]

theorem height_transport (ha : Continuous a) (hb : ∀ i j, Continuous (b i j))
    (hr : ∀ y z, (y,z) ∈ locus a → (y,star z) ∈ locus a)
    (hc : Stratifies a b T) (ht : ∀ k, OnFaces T {y | pairTest a k y = 0})
    (i : Fin n) {y z : Y} (e : Shared T y z)
    (hy : (y,(height a i y : ℂ)) ∈ locus a) :
    (z,(height a i z : ℂ)) ∈ locus a ∧ ∀ j, cutValue b j y (height a i y : ℂ) = 0 →
      cutValue b j z (height a i z : ℂ) = 0 := by
  have ho := over_faces_of_count (proper ha) (isOpenMap ha) (finite a) hc.total
  obtain ⟨s,hs,hs'⟩ := e
  have hm := hs.mem (T.homeomorph y).property
  let S := stratum T s
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp (stratum_preconnected hm)
  let x : locus a := ⟨(y,height a i y),hy⟩
  obtain ⟨u,hu,he⟩ := section_on_stratum (x := x) ho hm hs
  change u y = x at he
  have hu' : Continuous (fun v : S => u v.val) := continuousOn_iff_continuous_domRestrict.mp hu.1
  let w (v : S) := (u v.val).val.2.re
  have hw : Continuous w := Complex.continuous_re.comp
    (continuous_snd.comp (continuous_subtypeVal.comp hu'))
  have hval (v : S) : ∃ j, w v = height (family S a) j v := by
    obtain ⟨j,hj⟩ := height_at_root (a := a) (y := proj a (u v.val)) (z := (u v.val).val.2)
      (u v.val).property
    rw [hu.2 _ v.property] at hj
    exact ⟨j,hj⟩
  have htest (k : Fin (n*n+1)) (v t : S) : pairTest (family S a) k v = 0 ↔
      pairTest (family S a) k t = 0 :=
    ⟨(ht k).shared ⟨s,v.property,t.property⟩,(ht k).shared ⟨s,t.property,v.property⟩⟩
  have hH := branch_height (ha.comp continuous_subtypeVal) htest w hw hval i ⟨y,hs⟩ ⟨z,hs'⟩
    (by change (u y).val.2.re = _; rw [he]; rfl)
  have ez : proj a (u z) = z := hu.2 z hs'
  have same : SameSheet (proj a) T x (u z) :=
    ⟨s,hm,hs,by rw [ez]; exact hs',u,hu,he,congrArg u ez⟩
  have hreal : u z ∈ realPart a :=
    same.marked ho (finite a) hc.total (closed_realPart a) (real_sheets ha hr hc.total)
      (Complex.conj_ofReal _)
  have eq : (u z).val = (z,(height a i z : ℂ)) :=
    Prod.ext ez ((Complex.conj_eq_iff_re.mp hreal).symm.trans (congrArg Complex.ofReal hH))
  refine ⟨eq ▸ (u z).property,?_⟩
  intro j hj
  have hcut : u z ∈ cut a b j := same.marked ho (finite a) hc.total (closed_cut a hb j)
    (hc.marked j) hj
  change cutValue b j (u z).val.1 (u z).val.2 = 0 at hcut
  rwa [eq] at hcut

theorem height_data (ha : Continuous a) (hb : ∀ i j, Continuous (b i j))
    (hr : ∀ y z, (y,z) ∈ locus a → (y,star z) ∈ locus a)
    (hc : Stratifies a b T) (ht : ∀ k, OnFaces T {y | pairTest a k y = 0}) :
    HeightData a b T := by
  have h (i : Fin n) : Continuous (fun y => (height a i y : ℂ)) :=
    Complex.continuous_ofReal.comp (height_continuous ha i)
  have hz (i : Fin n) : OnFaces T {y | (y,(height a i y : ℂ)) ∈ locus a} :=
    ⟨(closed_locus ha).preimage (continuous_id.prodMk (h i)),fun e hy =>
      (height_transport ha hb hr hc ht i e hy).1⟩
  refine ⟨hc,?_,hz,?_⟩
  · intro i j
    refine ⟨isClosed_eq (height_continuous ha i) (height_continuous ha j),?_⟩
    rintro y z ⟨s,hy,hz'⟩ he
    let S := stratum T s
    let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp
      (stratum_preconnected (hy.mem (T.homeomorph y).property))
    have htest (k : Fin (n*n+1)) (v t : S) : pairTest (family S a) k v = 0 ↔
        pairTest (family S a) k t = 0 :=
      ⟨(ht k).shared ⟨s,v.property,t.property⟩,(ht k).shared ⟨s,t.property,v.property⟩⟩
    exact height_eq (ha.comp continuous_subtypeVal) htest i j ⟨y,hy⟩ ⟨z,hz'⟩ he
  intro i j
  have hv : Continuous (fun y => cutValue b j y (height a i y : ℂ)) :=
    continuous_finsetSum _ fun k _ => (hb j k).mul ((h i).pow k.val)
  refine ⟨(hz i).closed.inter (isClosed_eq hv continuous_const),?_⟩
  intro y z e hy
  have hm := height_transport ha hb hr hc ht i e hy.1
  exact ⟨hm.1,hm.2 j hy.2⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
