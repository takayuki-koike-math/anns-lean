module

public import Oka.ForsterIdealFibre

/-! Surjections lift multiples of powers of the maximal ideal, so quotienting by a vanishing ideal preserves the fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension AnalyticSets
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]
variable {U : Set X}

theorem lift_power (f : M ⟶ N) [Epi f] (x : X) (n : ℕ) (z : G X.scalars N x)
    (h : z ∈ JetInterpolation.power X.T X.scalars N x n) :
    ∃ t ∈ JetInterpolation.power X.T X.scalars M x n, morph X.scalars x f t = z := by
  let _ := StalkRing.ring X.T x
  let _ := StalkModule.structureAt X.scalars M x
  let _ := StalkModule.structureAt X.scalars N x
  refine Submodule.smul_induction_on (p := fun z =>
    ∃ t ∈ JetInterpolation.power X.T X.scalars M x n, morph X.scalars x f t = z) h ?_ ?_
  · intro r hr v _
    obtain ⟨a,rfl⟩ := ComplexStalk.onto X.scalars x f v
    exact ⟨StalkModule.act r a,Submodule.smul_mem_smul hr Submodule.mem_top,
      StalkModule.act_natural X.scalars x f r a⟩
  · rintro y w ⟨a,u,rfl⟩ ⟨b,v,rfl⟩
    exact ⟨a+b,Submodule.add_mem _ u v,map_add _ _ _⟩

theorem fibreMap_inj (f : M ⟶ N) [Epi f] (x : X)
    (h : ∀ v, morph X.scalars x f v = 0 → residue M x v = 0) :
    Function.Injective (fibreMap f x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨t,rfl⟩ := (multiples X.T X.scalars M x).mkQ_surjective v
  have j : morph X.scalars x f t ∈ multiples X.T X.scalars N x :=
    (Submodule.Quotient.mk_eq_zero _).mp hv
  obtain ⟨w,m,e⟩ := lift_power f x 1 _ j
  have g := h (t-w) (by rw [map_sub,e,sub_self])
  have i : residue M x w = 0 := (Submodule.Quotient.mk_eq_zero _).mpr m
  rw [map_sub,i,sub_zero] at g
  exact g

theorem reduce_bijective (P : ClosedIdeal X) (m : Coherent X.R M) (h : x ∈ P.locus) :
    Function.Bijective (fibreMap (reduce P M) x) := by
  refine ⟨fibreMap_inj _ _ ?_,fibreMap_onto _ _⟩
  intro v hv
  let _ := StalkRing.ring X.T x
  let _ := StalkModule.structureAt X.scalars M x
  have e := (IdealFamily.zeros_iff X.T X.atlas P.ideal x).mp h
  exact (project_zero X.T X.scalars M x v).mpr
    (Submodule.smul_mono e le_rfl ((P.finite.kernel X.T X.scalars m.1 v).mp hv))
end Oka.Grauert.Forster
