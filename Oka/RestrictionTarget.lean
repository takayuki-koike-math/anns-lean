module

public import Oka.RestrictionStrata
public import Oka.FibreStalkMap

/-! Any map to the pushforward determines a semilinear map on stalks over the restriction homomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable {K : SheafOfModules.{0} (B.induced E).R} (w : M ⟶ push (map D E) K)

abbrev inducedScalars (E : Set Y) : ℂ →+* Coeff (B.induced E).R ⊤ :=
  (pull (map D E) ⊤).comp c

abbrev applySection (s : Sec M U) : Sec K (cut E U) :=
  upstairs (map D E) K U (action w U s)

abbrev target (p : E) :=
  ComplexStalk.G (inducedScalars D c E) K p

def evaluate (p : E) : ComplexStalk.G c M p.val →ₗ[ℂ] target D c (K := K) p :=
  (LinearMap.proj (⟨p,rfl⟩ : Fiber (inclusion E) p.val)).comp
    ((FibreStalk.toFibre (map D E) c (inducedScalars D c E) K rfl p.val).comp
      (ComplexStalk.morph c p.val w))

theorem evaluate_germ (hp : p.val ∈ U) (s : Sec M U) :
    evaluate D c w p (ComplexStalk.germ c M hp s) =
      ComplexStalk.germ (inducedScalars D c E) K
        (show p ∈ cut E U from hp) (applySection D w s) := by
  unfold evaluate
  rw [LinearMap.comp_apply,LinearMap.comp_apply,ComplexStalk.morph_germ]
  exact congrFun (FibreStalk.value_germ (map D E) c (inducedScalars D c E) K hp
    (action w U s)) ⟨p,rfl⟩

def semilinear (p : E) :
    let _ := structureAt c M p.val
    let _ := structureAt (inducedScalars D c E) K p
    ComplexStalk.G c M p.val →ₛₗ[toStalk D p] target D c (K := K) p := by
  let _ := structureAt c M p.val
  let _ := structureAt (inducedScalars D c E) K p
  exact {
    toFun := evaluate D c w p
    map_add' := map_add _
    map_smul' := by
      intro z x
      obtain ⟨U,h,r,s,rfl,rfl⟩ := representatives z x
      change evaluate D c w p (act _ _) = act _ (evaluate D c w p _)
      rw [act_germ,evaluate_germ,evaluate_germ,toStalk_germ,act_germ]
      unfold applySection
      rw [map_smul]
      rfl
  }
end Oka.Grauert.Restriction
