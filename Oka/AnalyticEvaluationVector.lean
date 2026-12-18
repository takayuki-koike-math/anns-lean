module

public import Oka.AnalyticGermCoordinates

/-! Composition and pairing of holomorphic vectors on a reduced analytic source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticEvaluation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x : X} {y : Y}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {I J : Type}
variable {u : X → V} {v : Y → V} {F : V → ℂ}

theorem compose [FiniteDimensional ℂ V] (a : Atlas A)
    (h : VectorHol A x u) (l : AnalyticAt ℂ F (u x)) : Hol A x (F ∘ u) := by
  obtain ⟨d,Z,z,w,m⟩ := exists_model a x
  obtain ⟨g,hg,e⟩ := m.atPoint.vector h
  exact (m.atPoint.pull (l.comp_of_eq hg e.self_of_nhds.symm)).congr
    (e.mono fun _ he => congrArg F he.symm)

theorem vector_pair {w : X → W} (h : VectorHol A x u) (k : VectorHol A x w) :
    VectorHol A x (fun z => (u z,w z)) := by
  intro l
  let i := ContinuousLinearMap.inl ℂ V W
  let j := ContinuousLinearMap.inr ℂ V W
  refine ((h (l.comp i)).add (k (l.comp j))).congr ?_
  refine Eventually.of_forall fun z => ?_
  change l (u z,0) + l (0,w z) = l (u z,w z)
  rw [← map_add]
  simp

theorem vector_tuple [Fintype I] (a : Atlas A) {t : X → I → ℂ} (h : ∀ i, Hol A x (fun z => t z i)) :
    VectorHol A x t := by
  intro l
  have k := hol_sum Finset.univ (fun i z => t z i * l (Pi.single i 1))
    (fun i _ => (h i).mul (hol_const a (l (Pi.single i 1))))
  refine k.congr (Eventually.of_forall fun z => ?_)
  have e : ∑ i, t z i • (Pi.single i (1 : ℂ) : I → ℂ) = t z := by
    simpa using add_differences (0 : I → ℂ) (t z)
  have he := congrArg l e
  simp only [map_sum,map_smul,smul_eq_mul] at he
  exact he
end Oka.Grauert.AnalyticEvaluation
