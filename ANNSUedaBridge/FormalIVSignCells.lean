module

public import ANNSUedaBridge.FormalIVBasicSigns

/-! # ANNS IV.2.14. Every finite sign description has the finite union form -/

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

/-- A sign stratum is given by vanishing equations and strictly positive tests. -/
theorem sign_cell [Finite I] (f : I → E → ℝ) (d : ∀ i, AnalyticAt ℝ (f i) x) (z : E) :
    BasicAt {y | SameSigns f z y} x := by
  let p (i : I) := if f i z = 0 then f i else fun _ => (0 : ℝ)
  let q (i : I) := if f i z < 0 then -(f i) else
    if f i z = 0 then (fun _ => (1 : ℝ)) else f i
  have h (i : I) : AnalyticAt ℝ (p i) x := by
    unfold p
    split
    · exact d i
    · exact analyticAt_const
  have b (i : I) : AnalyticAt ℝ (q i) x := by
    unfold q
    split
    · exact (d i).neg
    · split
      · exact analyticAt_const
      · exact d i
  refine ⟨I,I,inferInstance,inferInstance,p,q,h,b,Eventually.of_forall fun y => ?_⟩
  change (∀ i, (_ ↔ _) ∧ (_ ↔ _)) ↔ _
  rw [← forall_and]
  apply forall_congr'
  intro i
  rcases lt_trichotomy (f i z) 0 with l | l | l
  · simp [p,q,l,l.ne,l.le,and_iff_left_of_imp le_of_lt]
  · simp [p,q,l,le_antisymm_iff]
    exact and_comm
  · simp [p,q,l.not_gt,l.not_ge,l.ne',not_lt,not_le,and_iff_right_of_imp le_of_lt]

theorem SignsAt.finiteUnion (a : SignsAt K x) : FiniteUnionAt K x := by
  obtain ⟨I,l,f,U,d,v,m⟩ := a
  let code (y : E) (i : I) := (decide (f i y < 0), decide (f i y ≤ 0))
  let J := code '' (K ∩ U)
  have r (p : J) : ∃ z ∈ K ∩ U, code z = p.val := p.property
  choose z u b using r
  refine ⟨J,inferInstance,fun t => {y | SameSigns f (z t) y},fun t => sign_cell f d _,?_⟩
  filter_upwards [v] with y hy
  constructor
  · intro ky
    let t : J := ⟨code y,y,⟨ky,hy⟩,rfl⟩
    refine ⟨t,?_⟩
    intro i
    have e : code (z t) i = code y i := congrFun (b t) i
    simpa only [code,Prod.mk.injEq,decide_eq_decide] using e
  · rintro ⟨t,ht⟩
    exact (m _ (u t).2 _ hy ht).mp (u t).1

theorem signs_iff : SignsAt K x ↔ FiniteUnionAt K x :=
  ⟨SignsAt.finiteUnion,FiniteUnionAt.signs⟩

end Along

end ANNS.ChapterIV.SteinLimit
