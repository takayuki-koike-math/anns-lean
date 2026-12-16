module

public import ANNS.ChapterII.FamilyMVClass
public import ANNS.ChapterII.SupportChangeCochain

/-! # ANNS II.3.73–74. The connecting map is the common derivative, with the U minus V convention. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Diagram

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

open CompactMV
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
variable (D : Diagram E X) {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)

variable [LocallyCompactSpace X]

attribute [local instance] MayerVietoris.identityForget MayerVietoris.identityAdditive
  MayerVietoris.identityHomology

/-- A lift is a pair supported in U and V whose difference gives the input cocycle.
Its two derivatives agree and are supported in the intersection. -/
theorem connecting_class (h : U ⊔ V = ⊤) (q : ℕ)
    (c : D.relCycles ⊤ q) (u : D.Term (withinOpen U) q) (v : D.Term (withinOpen V) q)
    (huv : u.val - v.val = c.val.val)
    (z : D.relCycles (U ⊓ V) (q+1)) (hu : z.val.val = D.δ q u.val)
    (hv : z.val.val = D.δ q v.val) :
    D.connecting k h q (D.relClass ⊤ q c) = D.relClass (U ⊓ V) (q+1) z := by
  let R := Coeff X
  let P := onOpen R D.K U
  let Q := onOpen R D.K V
  let b := CochainPair.pair (B := P) (C := Q) q u v
  have hb : (mv R D.K U V).g.f q b = c.val :=
    (CochainPair.desc (extendComplex R D.K (le_top : U ≤ ⊤))
      (extendComplex R D.K (le_top : V ≤ ⊤)) q u v).trans (Subtype.ext huv)
  have he : (mv R D.K U V).f.f (q+1) z.val = (P ⊞ Q).d q (q+1) b := by
    refine (CochainPair.lift (extendComplex R D.K (inf_le_left : U ⊓ V ≤ U))
      (extendComplex R D.K (inf_le_right : U ⊓ V ≤ V)) (q+1) z.val).trans ?_
    refine Eq.trans ?_ (CochainPair.d (B := P) (C := Q) q u v).symm
    exact congrArg₂ (CochainPair.pair (B := P) (C := Q) (q+1))
      ((Subtype.ext hu).trans (D.rel_d U q u).symm)
      ((Subtype.ext hv).trans (D.rel_d V q v).symm)
  have e := D.fine_res k
  have hd : (fine_shortExact R D.K h e.fine).δ q (q+1) rfl (D.fineClass ⊤ q c) =
      D.fineClass (U ⊓ V) (q+1) z :=
    (fine_shortExact R D.K h e.fine).δ_apply q (q+1) rfl c.val (D.rel_closed ⊤ q c) b hb
      z.val he (q+2) (by simp)
  rw [← D.relative_class k,connecting_apply,← D.relative_class k (U ⊓ V),← AddCommGrpCat.comp_apply,
    ← fine_boundary (Coeff X) (D.fine_res k) h q,AddCommGrpCat.comp_apply]
  exact congrArg (D.relativeAdd k (U ⊓ V) (q+1))
    (congrArg (fun t : CompactMV.H R D.K (U ⊓ V) (q+1) ↦
      (fineIso R e (U ⊓ V) (q+1)).hom t) hd)

end ANNS.ChapterII.LocalDeRham.Diagram
