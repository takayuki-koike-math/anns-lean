module

public import Oka.StalkPowerBound
public import Oka.ParameterNaturality
public import Oka.LinearTower

/-! Stalkwise powers, transition maps and the adic comparison. The left tower uses literal linear quotients by parameter powers. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
variable (M) (z : Coeff S ⊤) (q : ℕ)
open ComplexStalk
variable (c : ℂ →+* Coeff S ⊤) (p : Y)


def reductions (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
    (L : SheafOfModules.{0} S) (p : Y) (z : Coeff S ⊤) :
    Tower.Transitions (fun n => Reduction D c L p (z^n)) :=
  fun k n => Submodule.mapQ _ _ LinearMap.id (by
    rintro _ ⟨x,rfl⟩
    exact ⟨scale D c L p (z^k) x,by rw [pow_add,scale_mul]; rfl⟩)

def images : Tower.Transitions (fun n => G c (image u (fibre u M (z^n)) q) p) :=
  fun k n => morph c p (transition u (pow_add z k n) M q)

def adicMap (n : ℕ) : Reduction D c (image u M q) p (z^n) →ₗ[ℂ]
    G c (image u (fibre u M (z^n)) q) p :=
  (morph c p (comparison u M (z^n) q)).comp
    (quotientEquiv c p (times D (image u M q) (z^n))).toLinearMap

theorem adicMap_mk (n : ℕ) (x : G c (image u M q) p) :
    adicMap u M z q c p n (Submodule.Quotient.mk x) = morph c p (res u M (z^n) q) x := by
  rw [adicMap,LinearMap.comp_apply,LinearEquiv.coe_coe,quotientEquiv_mk,← ComplexStalk.comp,
    π_comparison]

theorem compatible (k n : ℕ) (x : Reduction D c (image u M q) p (z^(k+n))) :
    images u M z q c p k n (adicMap u M z q c p (k+n) x) =
      adicMap u M z q c p n (reductions D c (image u M q) p z k n x) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have e : res u M (z^(k+n)) q ≫ transition u (pow_add z k n) M q = res u M (z^n) q := by
    rw [res,transition,← Functor.map_comp,proj,π_reduce,Category.id_comp]
  rw [adicMap_mk,images,← ComplexStalk.comp,e,reductions,Submodule.mapQ_apply,
    adicMap_mk,LinearMap.id_apply]

abbrev completion (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
    (L : SheafOfModules.{0} S) (p : Y) (z : Coeff S ⊤) :=
  ↥(Tower.limit (reductions D c L p z))

abbrev formalImages := ↥(Tower.limit (images u M z q c p))

def formalMap : completion D c (image u M q) p z →ₗ[ℂ] formalImages u M z q c p :=
  Tower.map (adicMap u M z q c p) (compatible u M z q c p)

end Oka.Grauert.Parameter
