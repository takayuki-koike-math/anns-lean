module

public import ANNS.ChapterI.MonoUniversal

/-! # Deck transformations and the based path model of the cover
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Flat.PathAtlas

open AlgebraicTopology Path.Homotopic.Quotient
variable {X ι : Type*} [TopologicalSpace X] {b : X} (T : PathAtlas b ι)
  [LocallyPathConnectedSpace X]

def index (x : X) : ι := (T.cover x).choose
def read (z : T.Cover) : Loop b := (discreteGroupEquiv _ (show Deck b from z.2))

def translate (g : Pi1 X b) (z : T.Cover) : T.Cover :=
  ⟨z.1,identityRep b (T.read z * MulOpposite.op g)⟩

theorem translate_one (z : T.Cover) : T.translate 1 z = z := by
  rw [translate,MulOpposite.op_one,mul_one]
  rfl

theorem translate_mul (g h : Pi1 X b) (z : T.Cover) :
    T.translate (g*h) z = T.translate g (T.translate h z) := by
  change (⟨z.1,identityRep b (T.read z * MulOpposite.op (g*h))⟩ : T.Cover) =
    ⟨z.1,identityRep b (T.read z * MulOpposite.op h * MulOpposite.op g)⟩
  rw [MulOpposite.op_mul,mul_assoc]

theorem translate_lift (g : Pi1 X b) (i : ι) (x : T.U i) (a : Deck b) :
    T.translate g (T.universalDatum.chartLift i (x,a)) =
      T.universalDatum.chartLift i (x,a * identityRep b (MulOpposite.op g)) := by
  change (⟨x.val,T.universalDatum.transition (T.index x) i x * a *
    identityRep b (MulOpposite.op g)⟩ : T.Cover) =
      ⟨x.val,T.universalDatum.transition (T.index x) i x *
        (a * identityRep b (MulOpposite.op g))⟩
  rw [mul_assoc]

theorem translate_continuous (g : Pi1 X b) : Continuous (T.translate g) := by
  rw [(T.universalDatum.isQuotientMap_gluingMap (F := Deck b)).continuous_iff]
  apply continuous_sigma
  intro i
  change Continuous (fun p ↦ T.translate g (T.universalDatum.chartLift i p))
  simp only [T.translate_lift]
  have hc : Continuous (fun a : Deck b ↦ a * identityRep b (MulOpposite.op g)) :=
    continuous_of_discreteTopology
  exact (T.universalDatum.continuous_chartLift i).comp
    (continuous_fst.prodMk (hc.comp continuous_snd))

def deck (g : Pi1 X b) : T.Cover ≃ₜ T.Cover where
  toFun := T.translate g
  invFun := T.translate g⁻¹
  left_inv z := by rw [← T.translate_mul,inv_mul_cancel,T.translate_one]
  right_inv z := by rw [← T.translate_mul,mul_inv_cancel,T.translate_one]
  continuous_toFun := T.translate_continuous _
  continuous_invFun := T.translate_continuous _

theorem deck_over (g : Pi1 X b) (z : T.Cover) : T.project (T.deck g z) = T.project z := rfl

end ANNS.CousinData.Flat.PathAtlas
