module

public import Oka.Crossing
public import Oka.GrauertEmbedded

/-! Separating two coordinate subspaces of arbitrary (possibly unequal) dimensions by a scalar coordinate. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]

namespace TwoAxes

/-- The two copies are marked by the scalar coordinates 0 and 1. -/
def separated : Set ((E × F) × ℂ) := {z |
  (z.1.2 = 0 ∧ z.2 = 0) ∨ (z.1.1 = 0 ∧ z.2 = 1)}

def left (x : E) : separated E F := ⟨((x,0),0),Or.inl ⟨rfl,rfl⟩⟩
def right (y : F) : separated E F := ⟨((0,y),1),Or.inr ⟨rfl,rfl⟩⟩
def origin : Crossing.axes E F := ⟨0,Or.inl rfl⟩

def forgetMark (z : separated E F) : Crossing.axes E F :=
  ⟨z.val.1,Or.imp And.left And.left z.property⟩

theorem left_ne_right (x : E) (y : F) : left E F x ≠ right E F y :=
  fun e => zero_ne_one (congrArg (fun z : separated E F => z.val.2) e)

theorem split_cases (z : separated E F) :
    left E F z.val.1.1 = z ∨ right E F z.val.1.2 = z := by
  rcases z.property with ⟨h,k⟩|⟨h,k⟩
  · exact Or.inl (Subtype.ext (Prod.ext (Prod.ext rfl h.symm) k.symm))
  exact Or.inr (Subtype.ext (Prod.ext (Prod.ext h.symm rfl) k.symm))

theorem onto : Function.Surjective (forgetMark E F) := by
  intro p
  rcases p.property with h|h
  · exact ⟨left E F p.val.1,Subtype.ext (Prod.ext rfl h.symm)⟩
  exact ⟨right E F p.val.2,Subtype.ext (Prod.ext h.symm rfl)⟩

theorem left_cont : Continuous (left E F) :=
  (continuous_id.prodMk continuous_const |>.prodMk continuous_const).subtype_mk _

theorem right_cont : Continuous (right E F) :=
  (continuous_const.prodMk continuous_id |>.prodMk continuous_const).subtype_mk _

theorem cont : Continuous (forgetMark E F) :=
  (continuous_fst.comp continuous_subtypeVal).subtype_mk _

def projection : TopCat.of (separated E F) ⟶ TopCat.of (Crossing.axes E F) :=
  TopCat.ofHom ⟨forgetMark E F,cont E F⟩

theorem proper : IsProperMap (projection E F) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨cont E F,?_⟩
  intro K hk
  have l : Continuous (fun x : Crossing.axes E F => left E F x.val.1) :=
    (left_cont _ _).comp (continuous_fst.comp continuous_subtypeVal)
  have r : Continuous (fun x : Crossing.axes E F => right E F x.val.2) :=
    (right_cont _ _).comp (continuous_snd.comp continuous_subtypeVal)
  apply ((hk.image l).union (hk.image r)).of_isClosed_subset
    (hk.isClosed.preimage (cont E F))
  intro z hz
  rcases split_cases E F z with e|e
  · exact Or.inl ⟨forgetMark E F z,hz,e⟩
  exact Or.inr ⟨forgetMark E F z,hz,e⟩

end TwoAxes
end Oka.Grauert.Normalize
