import ANNS.ChapterI.RegularCurrentConnecting
import ANNS.ChapterI.RegularCurrentInjection

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open ANNS TopologicalSpace MeasureTheory

variable {p q r : ℕ} (U V : Opens (ExteriorFormalAdjoint.Space p q))

-- The lift exists for every closed overlap form; the connecting class is
-- computed in the already defined ordinary Mayer-Vietoris sequence.
example (a : OpenDeRham.cycles (F := Fin r → ℂ) (U ⊓ V) p) :
    ∃ (b : OpenDeRham.Space (F := Fin r → ℂ) U p × OpenDeRham.Space (F := Fin r → ℂ) V p)
      (c : OpenDeRham.cycles (F := Fin r → ℂ) (U ⊔ V) (p+1)),
      OpenFormRestriction.difference U V p b=a.val ∧
      OpenFormRestriction.diagonal U V (p+1) c.val=OpenDeRham.pairD U V p b ∧
      (OpenFormRestriction.connecting U V p).hom (OpenDeRham.homologyClass (U ⊓ V) p a)=
        OpenDeRham.homologyClass (U ⊔ V) (p+1) c := by
  obtain ⟨b,c,hb,hc⟩ := OpenFormRestriction.connecting_representatives U V p a
  exact ⟨b,c,hb,hc,OpenFormRestriction.connecting_homologyClass U V p a b c hb hc⟩

-- Integrating this same lift computes the actual current connecting map,
-- including the sign for lowering the test degree and the q=0 endpoint.
example (a : OpenDeRham.cycles (F := Fin r → ℂ) (U ⊓ V) p)
    (b : OpenDeRham.Space (F := Fin r → ℂ) U p × OpenDeRham.Space (F := Fin r → ℂ) V p)
    (c : OpenDeRham.cycles (F := Fin r → ℂ) (U ⊔ V) (p+1))
    (hb : OpenFormRestriction.difference U V p b=a.val)
    (hc : OpenFormRestriction.diagonal U V (p+1) c.val=OpenDeRham.pairD U V p b) :
    (CurrentMayerVietoris.connecting (F := (Fin r → ℂ) →L[ℂ] ℂ) U V q).hom
        (EuclideanCurrents.homologyClass (U ⊓ V) (q+1) (OpenEuclideanForms.regularClosedCurrent (U ⊓ V) a))=
      EuclideanCurrents.homologyClass (U ⊔ V) q (OpenEuclideanForms.regularConnectingCurrent U V b c hc) :=
  OpenEuclideanForms.connecting_regularCurrent U V a b c hb hc
