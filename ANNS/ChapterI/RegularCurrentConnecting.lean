module

public import ANNS.ChapterI.RegularCurrentRestriction
public import ANNS.ChapterI.OpenConnectingRepresentatives
public import ANNS.ChapterI.CurrentConnectingRepresentatives

/-! # I.8.53: integration and the actual connecting homomorphisms

An ordinary Mayer-Vietoris lift gives a current lift by actual integration.
Both connecting maps are mathlib's existing long-exact-sequence maps.
The unsigned test-degree current convention contributes (-1)^(p+1);
the geometric current differential includes exactly this sign.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.OpenEuclideanForms

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] {p q : ℕ}
    (U V : Opens (ExteriorFormalAdjoint.Space p q))

theorem regularCurrent_unsigned_d (a : Space (F := F) U p) :
    EuclideanCurrents.differential U q (regularCurrent volume U (BundleConnection.rightBasis p q) a)=
      (-1 : ℂ)^(p+1) • regularCurrent volume U (BundleConnection.leftBasis p q) (d U a) := by
  have H : (-1 : ℂ)^(p+1) •
      EuclideanCurrents.differential U q (regularCurrent volume U (BundleConnection.rightBasis p q) a)=
        regularCurrent volume U (BundleConnection.leftBasis p q) (d U a) := regularCurrent_d U a
  have hs : (-1 : ℂ)^(p+1)*(-1 : ℂ)^(p+1)=1 := by rw [← mul_pow]; simp
  have HH := congrArg (fun T ↦ (-1 : ℂ)^(p+1) • T) H
  simpa only [smul_smul,hs,one_smul] using HH

def regularClosedCurrent (a : OpenDeRham.cycles (F := F) U p) :
    EuclideanCurrents.cycles (F := F →L[ℂ] ℂ) U (q+1) :=
  ⟨regularCurrent volume U (BundleConnection.rightBasis p q) a.val,by
    change EuclideanCurrents.differential U q _=0
    rw [regularCurrent_unsigned_d,show d U a.val=0 from a.property]
    change (-1 : ℂ)^(p+1) • regularCurrentLM (F := F) volume U (BundleConnection.leftBasis p q) 0=0
    rw [map_zero]
    apply ContinuousLinearMap.ext
    intro β
    change (-1 : ℂ)^(p+1)*0=0
    exact mul_zero _⟩

theorem regularCurrent_connecting_pair
    (b : Space (F := F) U p × Space (F := F) V p)
    (c : Space (F := F) (U ⊔ V) (p+1))
    (hc : OpenFormRestriction.diagonal U V (p+1) c=OpenDeRham.pairD U V p b) :
    CurrentMayerVietoris.pairRestriction U V q
      ((-1 : ℂ)^(p+1) • regularCurrent volume (U ⊔ V) (BundleConnection.leftBasis p q) c)=
        EuclideanCurrents.pairD U V q
          (regularCurrent volume U (BundleConnection.rightBasis p q) b.1,
           regularCurrent volume V (BundleConnection.rightBasis p q) b.2) := by
  rw [map_smul,regularCurrent_pairRestriction,hc]
  exact Prod.ext (regularCurrent_unsigned_d U b.1).symm (regularCurrent_unsigned_d V b.2).symm

def regularConnectingCurrent
    (b : Space (F := F) U p × Space (F := F) V p)
    (c : OpenDeRham.cycles (F := F) (U ⊔ V) (p+1))
    (hc : OpenFormRestriction.diagonal U V (p+1) c.val=OpenDeRham.pairD U V p b) :
    EuclideanCurrents.cycles (F := F →L[ℂ] ℂ) (U ⊔ V) q := by
  refine ⟨(-1 : ℂ)^(p+1) • regularCurrent volume (U ⊔ V) (BundleConnection.leftBasis p q) c.val,?_⟩
  exact CurrentMayerVietoris.connecting_cycle (F := F →L[ℂ] ℂ) U V q
      (regularCurrent volume U (BundleConnection.rightBasis p q) b.1,
       regularCurrent volume V (BundleConnection.rightBasis p q) b.2)
      ((-1 : ℂ)^(p+1) • regularCurrent volume (U ⊔ V) (BundleConnection.leftBasis p q) c.val)
      (regularCurrent_connecting_pair U V b c.val hc)

theorem connecting_regularCurrent
    (a : OpenDeRham.cycles (F := F) (U ⊓ V) p)
    (b : Space (F := F) U p × Space (F := F) V p)
    (c : OpenDeRham.cycles (F := F) (U ⊔ V) (p+1))
    (hb : OpenFormRestriction.difference U V p b=a.val)
    (hc : OpenFormRestriction.diagonal U V (p+1) c.val=OpenDeRham.pairD U V p b) :
    (CurrentMayerVietoris.connecting (F := F →L[ℂ] ℂ) U V q).hom
        (EuclideanCurrents.homologyClass (U ⊓ V) (q+1) (regularClosedCurrent (U ⊓ V) a))=
      EuclideanCurrents.homologyClass (U ⊔ V) q (regularConnectingCurrent U V b c hc) := by
  apply CurrentMayerVietoris.connecting_homologyClass U V q _
    (regularCurrent volume U (BundleConnection.rightBasis p q) b.1,
     regularCurrent volume V (BundleConnection.rightBasis p q) b.2)
  · change CurrentMayerVietoris.difference U V (q+1) _=regularCurrent volume (U ⊓ V) _ a.val
    rw [regularCurrent_difference,hb]
  · exact regularCurrent_connecting_pair U V b c.val hc

theorem exists_compatible_connecting_representatives
    (a : OpenDeRham.cycles (F := F) (U ⊓ V) p) :
    ∃ (b : Space (F := F) U p × Space (F := F) V p)
      (c : OpenDeRham.cycles (F := F) (U ⊔ V) (p+1))
      (hc : OpenFormRestriction.diagonal U V (p+1) c.val=OpenDeRham.pairD U V p b),
      OpenFormRestriction.difference U V p b=a.val ∧
      (OpenFormRestriction.connecting U V p).hom (OpenDeRham.homologyClass (U ⊓ V) p a)=
        OpenDeRham.homologyClass (U ⊔ V) (p+1) c ∧
      (CurrentMayerVietoris.connecting (F := F →L[ℂ] ℂ) U V q).hom
          (EuclideanCurrents.homologyClass (U ⊓ V) (q+1) (regularClosedCurrent (U ⊓ V) a))=
        EuclideanCurrents.homologyClass (U ⊔ V) q (regularConnectingCurrent U V b c hc) := by
  obtain ⟨b,c,hb,hc⟩ := OpenFormRestriction.connecting_representatives U V p a
  exact ⟨b,c,hc,hb,OpenFormRestriction.connecting_homologyClass U V p a b c hb hc,
    connecting_regularCurrent U V a b c hb hc⟩

end ANNS.OpenEuclideanForms
