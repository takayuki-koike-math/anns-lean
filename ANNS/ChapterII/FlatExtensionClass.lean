module

public import ANNS.ChapterII.FlatExtensionTrace
public import ANNS.ChapterII.FlatExtensionStalk
public import ANNS.ChapterII.CechGlobalCoefficients

/-! # II.3.117. Neighborhood comparison for locally constant coefficients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.Trace

universe u

variable {X : TopCat.{u}} {Z : Set X} {G : Type u} [AddCommGroup G]
    {ι κ : Type u} {U : ι → Opens X} {V : κ → Opens X} {n : ℕ}

open TopologicalComparison


def globalTrace (Z : Set X) (G : Type u) [AddCommGroup G] (n : ℕ)
    (hu : Z ⊆ (iSup U : Opens X)) (a : Hc (GX X G) U n) :
    Global (GX (TopCat.of Z) G) n :=
  globalCoeff (traceMap Z G) n (toGlobal Z (GX X G) n hu a)

theorem globalTrace_surj [T3Space X] (hZ : IsCompact Z)
    (x : Global (GX (TopCat.of Z) G) n) :
    ∃ (J : Type u) (_ : Finite J) (U : J → Opens X) (hu : Z ⊆ (iSup U : Opens X))
      (a : Hc (GX X G) U n), globalTrace Z G n hu a = x := by
  let e := (globalFunctor (TopCat.of Z) n).mapIso (traceIso Z G)
  obtain ⟨J,hJ,V,hv,a,ha⟩ := global_onto hZ (GX X G) n (e.inv x)
  refine ⟨J,hJ,V,hv,a,?_⟩
  have h : toGlobal Z (GX X G) n hv a = e.inv x := ha
  unfold globalTrace
  rw [h]
  exact ConcreteCategory.congr_hom e.inv_hom_id x

theorem globalTrace_eq_iff [T3Space X] (hZ : IsCompact Z)
    (hu : Z ⊆ (iSup U : Opens X)) (hv : Z ⊆ (iSup V : Opens X))
    (a : Hc (GX X G) U (n+1)) (b : Hc (GX X G) V (n+1)) :
    globalTrace Z G (n+1) hu a = globalTrace Z G (n+1) hv b ↔
      ∃ (J : Type u) (_ : Finite J) (T : J → Opens X) (_ : Z ⊆ (iSup T : Opens X))
        (r : Refinement U T) (s : Refinement V T),
        onH (GX X G).obj r (n+1) a = onH (GX X G).obj s (n+1) b := by
  rw [← equal_near_iff hZ hu hv a b]
  let e := (globalFunctor (TopCat.of Z) (n+1)).mapIso (traceIso Z G)
  exact ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).1.eq_iff

theorem globalTrace_refine (hu : Z ⊆ (iSup U : Opens X)) (hv : Z ⊆ (iSup V : Opens X))
    (r : Refinement U V) (z : Hc (GX X G) U n) :
    globalTrace Z G n hv (onH (GX X G).obj r n z) = globalTrace Z G n hu z := by
  unfold globalTrace
  rw [toGlobal_refine hu]

theorem globalTrace_cl (hu : Z ⊆ (iSup U : Opens X))
    (a : A (GX X G) U n) (ha : d (GX X G) U n a = 0) :
    globalTrace Z G n hu (cl a ha) =
      leg (GX (TopCat.of Z) G).obj n ((tr_cover_iff Z U).mpr hu)
        (cl (cm (tr Z ∘ U) (traceMap Z G) n (onC Z (GX X G) U n a))
          (by rw [d_cm,d_onC,ha,map_zero,map_zero])) := by
  change globalCoeff (traceMap Z G) n (leg (inv Z (GX X G)).obj n
    ((tr_cover_iff Z U).mpr hu) (onCoh Z (GX X G) U n (cl a ha))) = _
  rw [globalCoeff_leg,cl_onC,cl_cm]

end ANNS.ChapterII.OrderedCech.Comparison.Trace
