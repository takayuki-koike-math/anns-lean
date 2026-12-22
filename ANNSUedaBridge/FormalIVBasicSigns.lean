module

public import ANNSUedaBridge.FormalIVGermSigns

/-! # ANNS IV.2.14. The finite unions of analytic equations and strict inequalities of page 611 -/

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

/-- One system of real analytic equations and strict inequalities. -/
def BasicAt (K : Set E) (x : E) : Prop :=
  ∃ (I J : Type) (_ : Finite I) (_ : Finite J) (f : I → E → ℝ) (g : J → E → ℝ),
    (∀ i, AnalyticAt ℝ (f i) x) ∧ (∀ j, AnalyticAt ℝ (g j) x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ K ↔ (∀ i, f i y = 0) ∧ (∀ j, 0 < g j y)

/-- The finite union is allowed to be empty, as are the two lists in each system. -/
def FiniteUnionAt (K : Set E) (x : E) : Prop :=
  ∃ (I : Type) (_ : Finite I) (B : I → Set E), (∀ i, BasicAt (B i) x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ K ↔ ∃ i, y ∈ B i

theorem signs_positive [Finite I] (g : I → E → ℝ) (h : ∀ i, AnalyticAt ℝ (g i) x) :
    SignsAt {y | ∀ i, 0 < g i y} x := by
  refine ⟨I,inferInstance,g,univ,h,univ_mem,?_⟩
  intro y _ z _ e
  exact forall_congr' fun i => by rw [← not_le,← not_le,(e i).2]

theorem BasicAt.signs (a : BasicAt K x) : SignsAt K x := by
  obtain ⟨I,J,l,p,f,g,b,c,e⟩ := a
  have u : SignsAt {y | ∀ i, f i y = 0} x := signs_zero f b (Eventually.of_forall fun _ => Iff.rfl)
  exact (u.inter (signs_positive g c)).congr e

theorem FiniteUnionAt.signs (a : FiniteUnionAt K x) : SignsAt K x := by
  obtain ⟨I,l,B,h,e⟩ := a
  choose J t f U d v r using fun i => (h i).signs
  let _ (i : I) : Finite (J i) := t i
  have u : {y : E | ∀ i, y ∈ U i} ∈ 𝓝 x := eventually_all.mpr v
  refine ⟨Σ i, J i,inferInstance,fun s => f s.1 s.2,_,fun s => d s.1 s.2,inter_mem u e,?_⟩
  intro y hy z hz m
  exact Iff.trans hy.2 (Iff.trans (exists_congr fun i =>
    r i y (hy.1 i) z (hz.1 i) (fun j => m ⟨i,j⟩)) (Iff.symm hz.2))

end Along

end ANNS.ChapterIV.SteinLimit
