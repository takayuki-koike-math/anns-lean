module

public import ANNS.ChapterIII.ExponentialLogarithm

/-! # ANNS III.2.137. The exponential as a surjective map of sheaves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Picard
open ANNS.LineClass (Exp period period_ne)
open Function
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4600
set_option maxHeartbeats 1800000

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
open Potentials.FlatLines (hol UnitSec toUnit ScalarGerms scalar_section scalar_ext)
set_option synthInstance.maxHeartbeats 260000

abbrev O (R : LocRingSpC) : AbSheaf R.space.toTopCat :=
  (SheafOfModules.toSheaf (structureSheaf R)).obj (SheafOfModules.unit (structureSheaf R))

def expHom (h : IsComplexSpace R) (U : Opens R.space) :
    Sections R.space U →+ UnitSec R U where
  toFun s := Additive.ofMul (⟨exp h s,exp h (-s),
    by rw [← exp_add,add_neg_cancel,exp_zero],
    by rw [← exp_add,neg_add_cancel,exp_zero]⟩ : (Sections R.space U)ˣ)
  map_zero' := Additive.toMul.injective (Units.ext (exp_zero h))
  map_add' s t := Additive.toMul.injective (Units.ext (exp_add h s t))

def exponential (h : IsComplexSpace R) : O R ⟶ hol R where
  hom := {
    app := fun U ↦ AddCommGrpCat.ofHom (expHom h U.unop)
    naturality := by
      intro U V i
      ext s
      exact Additive.toMul.injective (Units.ext (exp_res h s i.unop.le)) }

theorem exponential_epi (h : IsComplexSpace R) : Epi (exponential h) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U y x hx
  let z := toUnit R y
  obtain ⟨u,hu⟩ := log_stalk h x _ (z.isUnit.map (germAt R hx))
  obtain ⟨V,hv,s,hs⟩ := R.space.presheaf.exists_germ_eq u
  let _ := h.noetherian x
  have eq : germAt R hv (exp h s) = germAt R hx z.val := by
    apply (on_exp h s ⟨x,hv⟩).unique
    exact (congrArg (fun a => Graph a (germAt R hx z.val)) hs).mpr hu
  obtain ⟨W,hw,i,j,he⟩ := R.space.presheaf.germ_eq x hv hx _ _ eq
  refine ⟨W,j.le,⟨R.space.presheaf.map i.op s,?_⟩,hw⟩
  exact Additive.toMul.injective (Units.ext ((exp_res h s i.le).trans he))

def lifted {f : U → ℂ} (hf : IsLocallyConstant f) : Sections R.space U :=
  (scalar_section (R:=R) hf).choose

theorem germ_lifted {f : U → ℂ} (hf : IsLocallyConstant f) (p : U) :
    germAt R p.property (lifted (R:=R) hf) = scalar R p.val (f p) :=
  (scalar_section (R:=R) hf).choose_spec p

theorem value_lifted {f : U → ℂ} (hf : IsLocallyConstant f) (p : U) :
    R.value p (lifted (R:=R) hf) = f p :=
  (congrArg (R.germValue p.val) (germ_lifted hf p)).trans (scalar_value R _ _)

end Picard

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
