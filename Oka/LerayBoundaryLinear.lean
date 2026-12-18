module

public import Oka.LerayBoundaryFormula

/-! Naturality and scalar compatibility of the Ext-normalized edge. The sign change preserves the Stein isomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LerayBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Resolution Canonical CategoryTheory.Category
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact)
variable {I : InjectiveResolution C.X₁} {J : InjectiveResolution C.X₃}
variable (T : Horseshoe.Twist C I J)
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)

theorem normalize_smul {A : Type*} [AddCommGroup A] {B : Type*} [Semiring B]
    [Module B A] (a : B) (q : ℕ) (x : A) :
    normalize q (a • x) = a • normalize q x :=
  (normalize_map ({ toFun := fun x => a • x, map_zero' := smul_zero a, map_add' := smul_add a } : A →+ A) q x).symm

variable {M N : SheafOfModules.{0} R} (q : ℕ)

theorem natural (a : M ⟶ N) (x : (under M).H q) :
    action (((direct σ).rightDerived q).map a) ⊤ (edge σ M q x) =
      edge σ N q (Sheaf.H.map (mapAb a) q x) := by
  rw [edge_apply,edge_apply,← Leray.natural σ q a x]
  exact normalize_map (action (((direct σ).rightDerived q).map a) ⊤).toAddMonoidHom q (Leray.edge σ M q x)

theorem smul (a : Coeff S ⊤) (x : (under M).H q) :
    edge σ M q (Sheaf.H.map (Serre.mult M (pull σ ⊤ a)) q x) =
      a • edge σ M q x := by
  rw [edge_apply,edge_apply,Leray.edge_smul,normalize_smul]

theorem bijective (h : Function.Bijective (Leray.edge σ M q)) :
    Function.Bijective (edge σ M q) :=
  (Function.Involutive.bijective (normalize_sq (A := Sec (Leray.imageSheaf σ M q) ⊤) q)).comp h

def linear (c : ℂ →+* Coeff S ⊤) (M : SheafOfModules.{0} R) (q : ℕ) :
    let _ := complexModule ((pull σ ⊤).comp c) M q
    let _ := sectionsModule c (Leray.imageSheaf σ M q)
    (under M).H q →ₗ[ℂ] Sec (Leray.imageSheaf σ M q) ⊤ := by
  let _ := complexModule ((pull σ ⊤).comp c) M q
  let _ := sectionsModule c (Leray.imageSheaf σ M q)
  exact { edge σ M q with map_smul' := fun z x => smul σ q (c z) x }
end Oka.Grauert.LerayBoundary
