module

public import Oka.FormalSystem

/-! Naturality of the adic comparison and maps of completed stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalFibre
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
open Cartan Parameter ComplexStalk
variable (w : M ⟶ N) (z : Coeff S ⊤) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)



def quotientMap (n : ℕ) :
    Reduction D c (Parameter.image u M q) p (z^n) →ₗ[ℂ]
      Reduction D c (Parameter.image u N q) p (z^n) :=
  Submodule.mapQ _ _ (morph c p (((direct u.σ).rightDerived q).map w)) (by
    rintro _ ⟨x,rfl⟩
    refine ⟨morph c p (((direct u.σ).rightDerived q).map w) x,?_⟩
    unfold scale
    rw [← ComplexStalk.comp,← ComplexStalk.comp,Parameter.natural])

theorem compatible_quotient (k n : ℕ)
    (x : Reduction D c (Parameter.image u M q) p (z^(k+n))) :
    reductions D c (Parameter.image u N q) p z k n (quotientMap u w z q c p (k+n) x) =
      quotientMap u w z q c p n (reductions D c (Parameter.image u M q) p z k n x) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

def onCompletion :
    completion D c (Parameter.image u M q) p z →ₗ[ℂ]
      completion D c (Parameter.image u N q) p z :=
  Tower.map (quotientMap u w z q c p) (compatible_quotient u w z q c p)

def onQuotient (m : ℕ) : fibre u M (z^m) ⟶ fibre u N (z^m) :=
  reduce T w (pull_factor u (one_mul (z^m)).symm)

theorem commute_quotient (k n : ℕ) :
    onQuotient u w z (k+n) ≫ reduce T (𝟙 N) (pull_factor u (pow_add z k n)) =
      reduce T (𝟙 M) (pull_factor u (pow_add z k n)) ≫ onQuotient u w z n := by
  unfold onQuotient
  rw [← cancel_epi (cokernel.π (times T M (pull u.σ ⊤ (z^(k+n))))),
    π_reduce_assoc,π_reduce,π_reduce_assoc,π_reduce,Category.id_comp,Category.id_comp]

theorem adic_natural (n : ℕ) (x : Reduction D c (Parameter.image u M q) p (z^n)) :
    adicMap u N z q c p n (quotientMap u w z q c p n x) =
      morph c p (((direct u.σ).rightDerived q).map (onQuotient u w z n))
        (adicMap u M z q c p n x) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [quotientMap,Submodule.mapQ_apply,adicMap_mk,adicMap_mk,← ComplexStalk.comp,
    ← ComplexStalk.comp,res,res,← Functor.map_comp,← Functor.map_comp,proj,proj,onQuotient,π_reduce]

end Oka.Grauert.FormalFibre
