module

public import ANNS.ChapterIII.WeierstrassSigns

/-! # ANNS IV.2.14. Finite local real analytic sign conditions -/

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

def SameSigns (f : I → E → ℝ) (y z : E) : Prop :=
  ∀ i, (f i y < 0 ↔ f i z < 0) ∧ (f i y ≤ 0 ↔ f i z ≤ 0)

/-- Local semianalyticity in the ambient space. The Boolean combination
is allowed to vary with the centre. -/
def SignsAt (K : Set E) (x : E) : Prop :=
  ∃ (I : Type) (_ : Finite I) (f : I → E → ℝ) (U : Set E),
    (∀ i, AnalyticAt ℝ (f i) x) ∧ U ∈ 𝓝 x ∧
      ∀ y ∈ U, ∀ z ∈ U, SameSigns f y z → (y ∈ K ↔ z ∈ K)

theorem SignsAt.congr (k : SignsAt K x) (e : ∀ᶠ y in 𝓝 x, y ∈ G ↔ y ∈ K) : SignsAt G x := by
  obtain ⟨I,l,f,U,h,a,m⟩ := k
  refine ⟨I,l,f,U ∩ {y | y ∈ G ↔ y ∈ K},h,inter_mem a e,?_⟩
  intro y hy z hz r
  exact hy.2.trans ((m _ hy.1 _ hz.1 r).trans hz.2.symm)

theorem SignsAt.pair (k : SignsAt K x) (g : SignsAt G x) :
    ∃ (I : Type) (_ : Finite I) (f : I → E → ℝ) (U : Set E),
      (∀ i, AnalyticAt ℝ (f i) x) ∧ U ∈ 𝓝 x ∧
      ∀ y ∈ U, ∀ z ∈ U, SameSigns f y z → (y ∈ K ↔ z ∈ K) ∧ (y ∈ G ↔ z ∈ G) := by
  obtain ⟨I,l,f,U,h,a,m⟩ := k
  obtain ⟨J,b,p,V,t,r,w⟩ := g
  refine ⟨I ⊕ J,inferInstance,Sum.elim f p,U ∩ V,?_,inter_mem a r,?_⟩
  · rintro (i|j)
    · exact h i
    · exact t j
  intro y hy z hz e
  exact ⟨m y hy.1 z hz.1 (fun i => e (.inl i)),w y hy.2 z hz.2 (fun j => e (.inr j))⟩

theorem SignsAt.inter (k : SignsAt K x) (g : SignsAt G x) : SignsAt (K ∩ G) x := by
  obtain ⟨I,l,f,U,h,a,m⟩ := k.pair g
  refine ⟨I,l,f,U,h,a,?_⟩
  intro y hy z hz r
  exact and_congr (m y hy z hz r).1 (m y hy z hz r).2

theorem SignsAt.diff (k : SignsAt K x) (g : SignsAt G x) : SignsAt (K \ G) x := by
  obtain ⟨I,l,f,U,h,a,m⟩ := k.pair g
  refine ⟨I,l,f,U,h,a,?_⟩
  intro y hy z hz r
  exact and_congr (m y hy z hz r).1 (not_congr (m y hy z hz r).2)

theorem signs_zero [Finite I] (f : I → E → ℝ) (h : ∀ i, AnalyticAt ℝ (f i) x)
    (e : ∀ᶠ y in 𝓝 x, y ∈ K ↔ ∀ i, f i y = 0) : SignsAt K x := by
  refine ⟨I,inferInstance,f,_,h,e,?_⟩
  intro y hy z hz r
  refine Iff.trans hy (Iff.trans (forall_congr' fun i => ?_) (Iff.symm hz))
  have b (a : ℝ) : a = 0 ↔ a ≤ 0 ∧ ¬a < 0 := by rw [not_lt]; exact le_antisymm_iff
  rw [b,b,(r i).1,(r i).2]

theorem signs_le [Finite I] (f : I → E → ℝ) (h : ∀ i, AnalyticAt ℝ (f i) x)
    (e : ∀ᶠ y in 𝓝 x, y ∈ K ↔ ∀ i, f i y ≤ 0) : SignsAt K x := by
  refine ⟨I,inferInstance,f,_,h,e,?_⟩
  intro y hy z hz r
  exact Iff.trans hy (Iff.trans (forall_congr' fun i => (r i).2) (Iff.symm hz))

end Along

end ANNS.ChapterIV.SteinLimit
