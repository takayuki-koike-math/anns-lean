module

public import ANNS.ChapterIII.AtlasPrimitive
public import ANNS.ChapterIII.SheafConnecting

/-! # ANNS III.2.78. Local linear conditions on germs, with the section groups of II.3.60. -/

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

variable {X Y : TopCat.{0}}
    {n m k : ℕ}
namespace HarmonicSequence

open Atlas ANNS.ChapterIII.Pluriharmonic
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped ComplexConjugate
attribute [local instance] OrderedCech.has_ext

variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

structure LinearLocal (X : TopCat.{0}) (M : Type) [AddCommGroup M] [Module ℂ M]
    extends AddLocal X M where
  smul_mem : ∀ {U : Opens X} {f : U → M} (c : ℂ), pred f → pred (c • f)

namespace LinearLocal

variable (P : LinearLocal X M)

def sections (U : Opens X) : Submodule ℂ (U → M) where
  carrier := {f | P.pred f}
  zero_mem' := P.zero_mem U
  add_mem' := P.add_mem
  smul_mem' c _ := P.smul_mem c

def restrict {U V : Opens X} (e : V ⟶ U) : P.sections U →ₗ[ℂ] P.sections V where
  toFun f := ⟨f.val ∘ e,P.res e f.val f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def presheaf : X.Presheaf (ModuleCat ℂ) where
  obj U := ModuleCat.of ℂ (P.sections U.unop)
  map i := ModuleCat.ofHom (P.restrict i.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def sheaf : X.Sheaf (ModuleCat ℂ) :=
  ⟨P.presheaf,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget (ModuleCat ℂ)) _).mpr
    (TopCat.subpresheafToTypes.isSheaf P.toLocalPredicate)⟩

abbrev ab : AbSheaf X := P.toAddLocal.sheaf

variable (Q : LinearLocal X N) (e : M →ₗ[ℂ] N)
    (he : ∀ {U : Opens X} {f : U → M}, P.pred f → Q.pred (e ∘ f))

include he in
def applyLinear (U : Opens X) : P.sections U →ₗ[ℂ] Q.sections U where
  toFun f := ⟨e ∘ f.val,he f.property⟩
  map_add' _ _ := Subtype.ext (funext (fun _ ↦ e.map_add _ _))
  map_smul' _ _ := Subtype.ext (funext (fun _ ↦ e.map_smul _ _))

include he in
def map : P.sheaf ⟶ Q.sheaf where
  hom := { app := fun U ↦ ModuleCat.ofHom (P.applyLinear Q e he U.unop)
           naturality := fun _ _ _ ↦ rfl }

include he in
def abMap : P.ab ⟶ Q.ab := P.toAddLocal.map Q.toAddLocal e.toAddMonoidHom he

end LinearLocal

end HarmonicSequence

end ANNS.ChapterIII.ComplexGeometry
