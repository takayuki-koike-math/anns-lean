module

public import Oka.RingedChartBasic
public import Oka.AtlasCoherence

/-! Descent of finite solutions of relations and coherence of the unit from open charts. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.OpenChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Ringed.Arrow R S f}
variable {U V W : Opens X} {P Q L : Opens Y} {x : X}

variable {I : Type} [Fintype I] (s : I → Coeff S P)

theorem equation_pull (l : Q ≤ P) (a : I → Coeff S Q) :
    pull σ Q (∑ i, a i * ρ S l (s i)) =
    ∑ i, pull σ Q (a i) * ρ R (pre_le f l) (pull σ P (s i)) := by
  simp only [map_sum,map_mul,← pull_res]

variable (e : OpenChart σ)
include e

theorem solve (h : Coherent R (SheafOfModules.unit R)) (u : f x ∈ P) :
    Solved S P (f x) I (fun i => Equation (SheafOfModules.unit S) s i) := by
  obtain ⟨U,l,r,L,fL,G,g,b⟩ := solved _ (pre f P) h (fun i => pull σ P (s i)) x u
  obtain ⟨Q,k,t,rfl⟩ := e.smaller l
  choose D d using fun j i => (e.sections Q t).surjective (G j i)
  refine ⟨Q,k,r,L,fL,D,?_,?_⟩
  · intro j
    change (∑ i, D j i * ρ S k (s i)) = 0
    apply (e.sections Q t).injective
    rw [map_zero,equation_pull]
    simp only [d]
    exact g j
  intro V z a ha y hy
  obtain ⟨w,rfl⟩ := t (z hy)
  change (∑ i, a i * ρ S (z.trans k) (s i)) = 0 at ha
  have c := congrArg (pull σ V) ha
  rw [equation_pull,map_zero] at c
  obtain ⟨T,m,o,H,rH⟩ := b (pre f V) (pre_le f z) (fun i => pull σ V (a i)) c w hy
  obtain ⟨B,p,q,rfl⟩ := e.smaller m
  choose A hA using fun i => (e.sections B q).surjective (H i)
  refine ⟨B,p,o,A,fun i => (e.sections B q).injective ?_⟩
  simp only [map_sum,map_mul,← pull_res,hA,d]
  exact rH i

omit e in
theorem coherent (c : ∀ y : Y, ∃ (T : Type) (_ : TopologicalSpace T)
    (R : TopCat.Sheaf RingCat.{0} (TopCat.of T)) (m : TopCat.of T ⟶ TopCat.of Y)
    (a : Arrow R S m), OpenChart a ∧ Coherent R (SheafOfModules.unit R) ∧ y ∈ Set.range m) :
    Coherent S (SheafOfModules.unit S) := by
  refine ⟨SiteSections.unit_isFiniteType _,?_⟩
  intro P n φ
  apply kernel_of_solved
  intro y hy
  obtain ⟨T,o,R,m,a,k,h,x,rfl⟩ := c y
  exact k.solve _ h hy
end Oka.Grauert.Ringed.OpenChart
