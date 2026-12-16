module

public import Oka.ConvexQuotient

/-! Topological properties of the global reduction and the direct image of the sheaf of holomorphic functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

theorem hull_singleton (a : Atlas A) (x : X) : A.hull {x} = Fiber (π A) (point A x) := by
  ext y
  constructor
  · intro h
    apply (same A y x).mpr
    intro t
    let u : A.Global := t - a.scalars (A.val t x)
    have e (z : X) : A.val u z = A.val t z - A.val t x := by
      simp only [u,Functions.val,map_sub,a.ev_scalars]
    have d := h u 0 (by rintro _ rfl; rw [e,sub_self,norm_zero])
    rw [e,norm_le_zero_iff,sub_eq_zero] at d
    exact d
  · exact fun h => ((same _ _ _).mp (Eq.symm h)).hull rfl

variable [LocallyCompactSpace X] (H : Convex A)
include H

theorem locally_compact : LocallyCompactSpace (Space A) := by
  have : WeaklyLocallyCompactSpace (Space A) := by
    constructor
    intro z
    obtain ⟨K,hK,i,_⟩ := exists_compact_between (fibre_compact H z) isOpen_univ (subset_univ _)
    have ho := closed H (interior K)ᶜ isOpen_interior.isClosed_compl
    have hw : z ∈ (point A '' (interior K)ᶜ)ᶜ := by
      rintro ⟨x,hx,e⟩
      exact hx (i e)
    refine ⟨_,hK.image (quotient A).continuous,mem_of_superset (ho.isOpen_compl.mem_nhds hw) ?_⟩
    intro y hy
    obtain ⟨x,rfl⟩ := (quotient A).surjective y
    exact ⟨x,interior_subset (Classical.byContradiction fun h => hy ⟨x,h,rfl⟩),rfl⟩
  infer_instance

theorem countable [SecondCountableTopology X] : SecondCountableTopology (Space A) :=
  SteinFactor.proper_countable (j := point A) (proper H) (quotient A).surjective

variable [T2Space X] [SecondCountableTopology X] (a : Atlas A)

include a

theorem descent : SteinFactor.Descent A (π A) := by
  refine ⟨quotient A,?_⟩
  intro V s x y e
  let U := pre (π A) V
  let t := fun z => if h : z ∈ U then A.ev ⟨z,h⟩ s else 0
  have v (z : U) : t z.val = A.ev z s := dite_eq_left z.property
  have ht : Hol A U t := ⟨s,fun z => (v z).symm⟩
  have h : A.hull {x.val} ⊆ U := by
    rw [hull_singleton a]
    intro z hz
    change point A z ∈ V
    rw [show point A z = point A x.val from hz]
    exact x.property
  exact (v x).symm.trans ((local_equality a H isCompact_singleton h rfl
    ((same _ _ _).mp e) ht).trans (v y))
end Oka.Grauert.Convexity
