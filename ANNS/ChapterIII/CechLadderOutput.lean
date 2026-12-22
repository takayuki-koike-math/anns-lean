module

public import ANNS.ChapterIII.CechLadderInput

/-! # ANNS III.2.161, (218). The actual quotient of global forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace DolbeaultTopology

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000


open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open CartanSerre (scalarModule cohomology)
open FormTopology
variable {E : Object A r} {F : Object A s}
variable (b : A.Pure n) (C : E.data.Encoding F.data p) (D : Cover E.data)
variable (h : IsComplexSpace A.object) (q : ℕ)

open Bidegree
open Oka.Transfer
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
variable {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X} {W T : Opens X}

open ANNS.ChapterIII.CechLadder
attribute [local instance] topologySec scalarSec
variable [AddCommGroup Y] [Module ℂ Y]

open LocalDeRham
variable {i j : ℕ}
set_option maxHeartbeats 3250000

variable [T2Space X] [SigmaCompactSpace X]
attribute [local instance] ANNS.ChapterII.sections_additive ANNS.ChapterII.OrderedCech.has_ext

attribute [local instance] zUniform zScalar
open ANNS.ChapterIII.DolbeaultQuotient
variable (ρ : Refinement (X:=TopCat.of X) U V)

def classD (x : ZD D p q) : cohomology A.object F.sheaf q :=
  sheafComparison b C q (D.algebraic p q (DolbeaultQuotient.quotient
    (D.differential p) (D.differential_sq p) q x))

theorem classD_quotient :
    let _ := byForms b C D q
    Topology.IsQuotientMap (classD b C D q) := by
  let _ : Module ℂ (cohomology A.object F.sheaf q) := scalarModule F.sheaf A.object.scalar q
  let _ := byForms b C D q
  exact (fromForms b C D q).toHomeomorph.isQuotientMap.comp
    (DolbeaultQuotient.quotient_map (D.differential p) (D.differential_sq p) q)

omit [T2Space X] [SigmaCompactSpace X] in
def prior : ∀ k : ℕ, D.Global p (k-1) →L[ℂ] ZD D p k
  | 0 => 0
  | j+1 =>
    { toLinearMap := NonnegativeCohomology.boundary (delta (D.differential p))
        (square (D.differential p) (D.differential_sq p)) j
      cont := (D.differential p j).continuous.subtype_mk _ }

theorem classD_iff (x y : ZD D p q) :
    classD b C D q x = classD b C D q y ↔ ∃ v, prior D q v = y-x := by
  unfold classD
  rw [(sheafComparison b C q).injective.eq_iff,(D.algebraic p q).injective.eq_iff,Eq.comm]
  let S := boundaries (delta (D.differential p)) (square (D.differential p) (D.differential_sq p)) q
  change S.mkQ y = S.mkQ x ↔ _
  rw [← sub_eq_zero,← map_sub]
  refine (Submodule.Quotient.mk_eq_zero S).trans ?_
  dsimp only [S]
  cases q with
  | zero =>
    constructor
    · intro h
      exact ⟨0,(show y-x = 0 from h).symm⟩
    · rintro ⟨v,h⟩
      exact (show y-x = 0 from h.symm)
  | succ q => exact Iff.rfl

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry
