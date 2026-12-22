module

public import ANNS.ChapterIII.ExponentialSheaf

/-! # ANNS III.2.137. Maps from locally constant sheaves to the additive structure sheaf -/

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

variable {G : Type} [AddCommGroup G]

abbrev Constants (R : LocRingSpC) (G : Type) [AddCommGroup G] (U : Opens R.space) :=
  (locallyConstant R.space.toTopCat G).group U

def constantsOn (R : LocRingSpC) (c : G →+ ℂ) (U : Opens R.space) :
    Constants R G U →+ Sections R.space U where
  toFun a := lifted (R:=R) (f:=c ∘ a.val) (IsLocallyConstant.comp a.property c)
  map_zero' := by
    apply TopCat.Presheaf.section_ext R.space.sheaf U
    intro p hp
    exact (germ_lifted (R:=R) (f:=c ∘ (0 : Constants R G U).val)
      (IsLocallyConstant.comp (0 : Constants R G U).property c) ⟨p,hp⟩).trans
      (by change scalar R p (c 0) = germAt R hp (0 : Sections R.space U); rw [map_zero,map_zero,map_zero])
  map_add' a b := by
    apply TopCat.Presheaf.section_ext R.space.sheaf U
    intro p hp
    let y : U := ⟨p,hp⟩
    have hg (d : Constants R G U) := germ_lifted (R:=R)
      (f:=c ∘ d.val) (IsLocallyConstant.comp d.property c) y
    refine (hg _).trans ?_
    change scalar R p (c (a.val y + b.val y)) = germAt R hp (_ + _)
    rw [map_add,map_add,map_add]
    exact congrArg₂ (· + ·) (hg a).symm (hg b).symm

theorem constants_germ (R : LocRingSpC) {U : Opens R.space} (c : G →+ ℂ) (a : Constants R G U) (x : U) :
    germAt R x.property (constantsOn R c U a) = scalar R x.val (c (a.val x)) :=
  germ_lifted (f:=c ∘ a.val) (R:=R) (IsLocallyConstant.comp a.property c) x

theorem constants_value (R : LocRingSpC) {U : Opens R.space} (c : G →+ ℂ) (a : Constants R G U) (x : U) :
    R.value x (constantsOn R c U a) = c (a.val x) :=
  (congrArg (R.germValue x.val) (constants_germ R c a x)).trans (scalar_value R _ _)

def constants (R : LocRingSpC) (c : G →+ ℂ) : GX R.space.toTopCat G ⟶ O R where
  hom := {
    app := fun U => AddCommGrpCat.ofHom (constantsOn R c U.unop)
    naturality := by
      intro U V i
      ext a
      apply TopCat.Presheaf.section_ext R.space.sheaf V.unop
      intro p hp
      exact (constants_germ R c ((GX R.space.toTopCat G).obj.map i a) ⟨p,hp⟩).trans
        ((constants_germ R c a ⟨p,i.unop.le hp⟩).symm.trans
          (germAt_res i.unop.le hp _).symm) }

abbrev integers (R : LocRingSpC) := constants R (Int.castAddHom ℂ)
abbrev reals (R : LocRingSpC) := constants R (Complex.ofRealHom.toAddMonoidHom)
abbrev complex (R : LocRingSpC) := constants R (AddMonoidHom.id ℂ)

end Picard

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
