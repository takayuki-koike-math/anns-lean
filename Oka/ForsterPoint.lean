module

public import Oka.ForsterBanach
public import Oka.SteinSolve
public import Oka.GrauertLocalCoherence
public import Oka.DiscreteAnalytic
public import Oka.GlobalConstants

/-! A Stein neighbourhood on which one finite family generates the ideal of a point on sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cut Cut.Charts
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]
variable {p : X}
open scoped Cut.Charts

structure PointGenerators (x : U) (v : I → Coeff A.R U) : Prop where
  zero : ∀ i, A.ev x (v i) = 0
  solve : ∀ s : Coeff A.R U, A.ev x s = 0 →
    ∃ t : I → Coeff A.R U, (∑ i, t i * v i) = s

theorem point_near [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (a : Atlas A) (H : IsStein A) (hp : p ∈ U) :
    ∃ (W : Opens X) (_ : W ≤ U) (h : p ∈ W) (I : Type) (_ : Fintype I)
        (v : I → Coeff A.R W), PointGenerators (⟨p,h⟩ : W) v := by
  obtain ⟨K,⟨n,k⟩,l⟩ := (compact_basis_nhds p).mem_iff.mp (U.isOpen.mem_nhds hp)
  obtain ⟨I,r,s,g⟩ := Presentation.compact_solve H
    (a.vanishing_coherent (a.analytic_finite (Set.finite_singleton p))) k
  obtain ⟨W,i,h,_,_,e⟩ := a.small_stein p ⟨interior K,isOpen_interior⟩
    (mem_interior_iff_mem_nhds.mpr n)
  have j : (W : Set X) ⊆ K := fun _ m => interior_subset (i m)
  let v := fun u => rst (A.vanishingIdeal {p}) (le_top (a := W)) (s u)
  refine ⟨W,fun _ m => l (j m),h,I,r,fun u => (v u).val,?_,?_⟩
  · exact fun u => (v u).property ⟨p,h⟩ rfl
  intro b hb
  have z : A.vanishes {p} b := by
    rintro ⟨x,t⟩ hx
    obtain rfl := (show x = p from hx)
    exact hb
  obtain ⟨q,hq⟩ := g W j e ⟨b,z⟩
  refine ⟨q,?_⟩
  change (∑ i, q i • v i) = _ at hq
  have eq := congrArg Subtype.val hq
  rw [Submodule.coe_sum] at eq
  exact eq
end Oka.Grauert.Forster
