module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Oka.LocalFamilies
public import Oka.SystemRelations

/-! Pushforward along a ringed map. Module and scalar restriction formulas. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Transfer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open AnalyticSheaf SiteSections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat (TopCat.of X)} {S : TopCat.Sheaf RingCat (TopCat.of Y)}
variable {U V W T : Opens Y} {I L K : Type}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D A B : Opens X} {M : SheafOfModules R}

theorem opens_continuous {A B : TopCat.{0}} (g : A ⟶ B) :
    (Opens.map g).IsContinuous (Opens.grothendieckTopology B) (Opens.grothendieckTopology A) :=
  inferInstance

scoped instance map_continuous (g : TopCat.of X ⟶ TopCat.of Y) :
    (Opens.map g).IsContinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) :=
  opens_continuous g

variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)

abbrev push (M : SheafOfModules R) : SheafOfModules S :=
  (SheafOfModules.pushforward (F := Opens.map f) σ).obj M

abbrev pull (U : Opens Y) : Coeff S U →+* Coeff R (pre f U) := (σ.hom.app (op U)).hom

theorem pull_res (j : W ≤ V) (a : Coeff S V) :
    ρ R (pre_le f j) (pull σ V a) = pull σ W (ρ S j a) :=
  congrArg (fun g => g a) (σ.hom.naturality (homOfLE j).op).symm

def upstairs (M : SheafOfModules R) (U : Opens Y) :
    Sec (push σ M) U ≃+ Sec M (pre f U) := AddEquiv.refl _

@[simp] theorem up_smul (a : Coeff S U) (s : Sec (push σ M) U) :
    upstairs σ M U (a • s) = pull σ U a • upstairs σ M U s := rfl

@[simp] theorem up_rst (j : W ≤ V) (s : Sec (push σ M) V) :
    upstairs σ M W (rst (push σ M) j s) = rst M (pre_le f j) (upstairs σ M V s) := rfl

local notation "N" => push σ (SheafOfModules.unit R)

def ringUp (U : Opens Y) : Sec (N) U ≃+ Coeff R (pre f U) := upstairs σ (SheafOfModules.unit R) U

@[simp] theorem ringUp_smul (a : Coeff S U) (s : Sec (N) U) :
    ringUp σ U (a • s) = pull σ U a * ringUp σ U s := rfl

@[simp] theorem ringUp_rst (j : W ≤ V) (s : Sec (N) V) :
    ringUp σ W (rst (N) j s) = ρ R (pre_le f j) (ringUp σ V s) := rfl

theorem base_span (hS : (N).IsFiniteType) (p : Y) :
    ∃ (V : Opens Y) (_ : p ∈ V) (K : Type) (_ : Fintype K) (B : K → Coeff R (pre f V)),
    ∀ (W : Opens Y) (i : W ≤ V) (t : Coeff R (pre f W)) (q : Y), q ∈ W →
      ∃ (T : Opens Y) (j : T ≤ W), q ∈ T ∧
        ∃ a : K → Coeff S T, (∑ k, pull σ T (a k) * ρ R (pre_le f (j.trans i)) (B k)) =
          ρ R (pre_le f j) t := by
  obtain ⟨V,hpV,K,fk,s,hs⟩ := getSections (N) hS p
  refine ⟨V,hpV,K,fk,fun k => ringUp σ V (s k),?_⟩
  intro W i t q hq
  obtain ⟨T,j,r,hqT,a,ha⟩ := hs W i ((ringUp σ W).symm t) q hq
  refine ⟨T,j,hqT,a,?_⟩
  change (∑ k, a k • rst (N) r (s k)) = rst (N) j ((ringUp σ W).symm t) at ha
  have he := congrArg (ringUp σ T) ha
  rw [map_sum,ringUp_rst,AddEquiv.apply_symm_apply] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro k _
  rw [ringUp_smul,ringUp_rst]

end Oka.Transfer
