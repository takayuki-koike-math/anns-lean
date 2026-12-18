module

public import Oka.NormalizeConductorIntermediate
public import Oka.AnnihilatorCokernel

/-! The direct conductor is the annihilator of the cokernel of the structure map on sheaves of modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}

variable (u : Grauert.Map B A j) (c : ℂ →+* Coeff A.R ⊤)

abbrev directUnit (u : Grauert.Map B A j) :=
  push u.ringMap (SheafOfModules.unit B.R)

theorem direct_range (h : p ∈ U) (s : Coeff (directRing j B.R) U) :
    germ (directRing j B.R) h s ∈ Set.range (algebraMap (baseStalk A p) (directStalk u p)) ↔
      ∃ y, ComplexStalk.morph c p (pullUnit u) y =
        ComplexStalk.germ c (directUnit u) h s := by
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨V,_,hv,a,rfl⟩ := StalkRing.repr r h
    rw [direct_germ] at hr
    obtain ⟨W,hw,i,k,e⟩ := StalkRing.common hr
    refine ⟨ComplexStalk.germ c (SheafOfModules.unit A.R) hv a,?_⟩
    rw [ComplexStalk.morph_germ,← ComplexStalk.at_res c i hw,← ComplexStalk.at_res c k hw]
    exact congrArg (ComplexStalk.germ c (directUnit u) hw) e
  rintro ⟨r,hr⟩
  obtain ⟨V,_,hv,a,rfl⟩ := ComplexStalk.repr r h
  rw [ComplexStalk.morph_germ] at hr
  obtain ⟨W,hw,i,k,e⟩ := ComplexStalk.common hr
  refine ⟨germ A.R hv a,?_⟩
  rw [direct_germ,← StalkRing.restrict (directRing j B.R) i hw,
    ← StalkRing.restrict (directRing j B.R) k hw]
  exact congrArg (germ (directRing j B.R) hw) e

theorem direct_product_range (h : p ∈ U) (a : Coeff A.R U) (s : Coeff (directRing j B.R) U) :
    algebraMap (baseStalk A p) (directStalk u p) (germ A.R h a) * germ (directRing j B.R) h s ∈
        Set.range (algebraMap (baseStalk A p) (directStalk u p)) ↔
      ∃ y, ComplexStalk.morph c p (pullUnit u) y =
        act (germ A.R h a) (ComplexStalk.germ c (directUnit u) h s) := by
  rw [direct_germ,← map_mul,act_germ]
  exact direct_range u c h _

theorem direct_annihilator (p : X) :
    directConductor u p = StalkAnnihilator.atPoint c (cokernel (pullUnit u)) p := by
  ext r
  rw [directConductor,Conductor.lower_iff,StalkAnnihilator.coker_iff]
  constructor
  · intro t z
    obtain ⟨U,h,a,s,rfl,rfl⟩ := StalkModule.representatives r z
    exact (direct_product_range u c h a s).mp (t _)
  intro t z
  obtain ⟨U,_,h,a,rfl⟩ := StalkRing.repr r (show p ∈ (⊤ : Opens X) from trivial)
  obtain ⟨V,i,hv,s,rfl⟩ := StalkRing.repr z h
  rw [← StalkRing.restrict A.R i hv a] at t ⊢
  exact (direct_product_range u c hv _ s).mpr (t _)
end Oka.Grauert.Normalize
