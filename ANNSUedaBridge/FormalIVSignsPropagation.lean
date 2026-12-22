module

public import ANNSUedaBridge.FormalIVTriangulatedPropagation
public import ANNSUedaBridge.FormalIVGermSigns

/-! # ANNS IV.2.14. Propagation for semianalytic germs in a finite dimensional space -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open Filter Topology
namespace Along
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K G C : Set E} {x : E} {I J : Type}

open ANNS.SimplicialStars ANNS.ChapterIII.Triangulations
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
variable [FiniteDimensional ℝ E]

/-- Only the germ of K is required to be closed. G itself need not be
closed, which permits removal of the singular locus. -/
theorem SignsAt.fitted (k : SignsAt K x) (g : SignsAt G x)
    (c : IsClosed C) (e : ∀ᶠ y in 𝓝 x, y ∈ K ↔ y ∈ C) : Fitted K G x := by
  intro W w
  obtain ⟨I,l,f,U,h,a,m⟩ := k.pair g
  let r := Homeomorph.addRight x
  have rx : r 0 = x := zero_add _
  have dr : AnalyticAt ℝ r 0 := analyticAt_id.add analyticAt_const
  have tx : Tendsto r (𝓝 0) (𝓝 x) := rx ▸ r.continuous.tendsto 0
  let b i := f i ∘ r
  have db (i : I) : AnalyticAt ℝ (b i) 0 := (h i).comp_of_eq dr rx
  have t : {y : E | ∀ i, ContinuousAt (b i) y} ∈ 𝓝 0 :=
    eventually_all.mpr fun i => (db i).eventually_analyticAt.mono fun _ s => s.continuousAt
  have d : {y : E | r y ∈ W ∧ r y ∈ U ∧ (r y ∈ K ↔ r y ∈ C)} ∈ 𝓝 0 :=
    tx (inter_mem w (inter_mem a e))
  obtain ⟨D,o,u,v,κ,T,s⟩ := WeierstrassLift.finite_dimensional E I b db _ (inter_mem d t)
  let j : D → E := fun z => r z.val
  have oj : IsOpenEmbedding j := r.isOpenEmbedding.comp o.isOpenEmbedding_subtypeVal
  have q : j ⁻¹' K = j ⁻¹' C := Set.ext fun z => (v z.property).1.2.2
  have zc : IsClosed (j ⁻¹' K) := q.symm ▸ c.preimage oj.continuous
  have t' {y z : D} (p : Shared T y z) : (j y ∈ K ↔ j z ∈ K) ∧ (j y ∈ G ↔ j z ∈ G) := by
    apply m _ (v y.property).1.2.1 _ (v z.property).1.2.1
    intro i
    have cb : Continuous (fun y : D => b i y.val) :=
      continuous_iff_continuousAt.mpr fun a' =>
        ((v a'.property).2 i).comp continuous_subtypeVal.continuousAt
    exact sign_on_faces cb (s i) p
  refine ⟨D,j,oj,⟨0,u⟩,rx,?_,κ,T,⟨zc,fun e' => (t' e').1.mp⟩,fun e' => (t' e').2.mp⟩
  rintro _ ⟨z,rfl⟩
  exact (v z.property).1.1

theorem SignsAt.propagates (k : SignsAt K x) (g : SignsAt G x)
    (c : IsClosed C) (e : ∀ᶠ y in 𝓝 x, y ∈ K ↔ y ∈ C) : Propagates K G x :=
  (k.fitted g c e).propagates

end Along

end ANNS.ChapterIV.SteinLimit
