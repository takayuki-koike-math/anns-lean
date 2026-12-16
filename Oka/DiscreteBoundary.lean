module

public import Oka.DiscreteSections
public import Oka.LinearBoundary

/-! Interpolation at closed discrete sets as a linear obstruction in ordinary sheaf cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Remmert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {E : Set X} {p : X} {U V W : Opens X}
open Cartan Serre Remmert


abbrev idealSequence (A : Functions X) (E : Set X) :=
  ShortComplex.mk (A.ideal E).ι (quotientMap A E) (cokernel.condition _)

theorem ideal_exact (A : Functions X) (E : Set X) : (idealSequence A E).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _)
    (inferInstanceAs (Mono (A.ideal E).ι)) (inferInstanceAs (Epi (quotientMap A E)))

def quotientValues (a : Atlas A) (E : Set X) :
    let _ := sectionsModule a.scalars (QuotientSheaf A E)
    Sec (QuotientSheaf A E) ⊤ →ₗ[ℂ] (E → ℂ) :=
  let _ := sectionsModule a.scalars (QuotientSheaf A E)
  { toFun := fun s x => value ⟨x.val,trivial⟩ x.property s
    map_add' := fun s t => funext fun x => value_add ⟨x.val,trivial⟩ x.property s t
    map_smul' := by
      intro z s
      ext x
      change value ⟨x.val,trivial⟩ x.property (a.scalars z • s) =
        z * value ⟨x.val,trivial⟩ x.property s
      rw [value_smul,a.ev_scalars] }

def quotientEquiv (a : Atlas A) (h : Isolated E) :
    let _ := sectionsModule a.scalars (QuotientSheaf A E)
    Sec (QuotientSheaf A E) ⊤ ≃ₗ[ℂ] (E → ℂ) :=
  let _ := sectionsModule a.scalars (QuotientSheaf A E)
  LinearEquiv.ofBijective (quotientValues a E)
    ⟨fun s t he => values_ext s t fun x hx => congrFun he ⟨x.val,hx⟩,
      fun f => (quotient_sections a h f).imp fun _ hs => funext hs⟩

/-- The obstruction to interpolating arbitrary prescribed values by one
global holomorphic function. -/
def obstruction (a : Atlas A) (h : Isolated E) :
    let _ := complexModule a.scalars (A.vanishingIdeal E) 1
    (E → ℂ) →ₗ[ℂ] (under (A.vanishingIdeal E)).H 1 :=
  let _ := sectionsModule a.scalars (QuotientSheaf A E)
  let _ := complexModule a.scalars (A.vanishingIdeal E) 1
  (boundary a.scalars (ideal_exact A E)).comp (quotientEquiv a h).symm.toLinearMap

theorem obstruction_zero (a : Atlas A) (h : Isolated E) (f : E → ℂ) :
    obstruction a h f = 0 ↔ ∃ s : A.Global, ∀ x : E, A.val s x.val = f x := by
  change boundary a.scalars (ideal_exact A E) ((quotientEquiv a h).symm f) = 0 ↔ _
  rw [boundary_zero]
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s,fun x => ?_⟩
    have he := congrFun ((quotientEquiv a h).eq_symm_apply.mp hs) x
    exact (value_map ⟨x.val,trivial⟩ x.property (A := A) s).symm.trans he
  · rintro ⟨s,hs⟩
    refine ⟨s,(quotientEquiv a h).eq_symm_apply.mpr (funext fun x => ?_)⟩
    exact (value_map ⟨x.val,trivial⟩ x.property (A := A) s).trans (hs x)

theorem obstruction_surjective (a : Atlas A) (h : Isolated E)
    (hv : Subsingleton ((under A.unit).H 1)) :
    Function.Surjective (obstruction a h) :=
  (boundary_surjective a.scalars (ideal_exact A E) hv).comp (quotientEquiv a h).symm.surjective

end Oka.Grauert.Remmert
