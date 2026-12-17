module

public import ANNS.ChapterIII.HomBundleChange

/-! # ANNS III.2.13. The sheaf of sections of Hom(E,F) is the internal sheaf Hom -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation A W s)
    {b : ∀ x, V x →ₗ[ℂ] W x}

namespace HomBundle

open InternalHom (homSheaf atOpen)

abbrev act (x : X) (a : V x →ₗ[ℂ] W x) (v : V x) : W x := a v

theorem evaluation {i : P.I} {j : Q.I} (hi : x ∈ P.U i) (hj : x ∈ Q.U j)
    (a : V x →ₗ[ℂ] W x) (v : V x) :
    asMatrix ((bundle P Q).data.read (i,j) x a) *ᵥ (P.read i x v) =
      Q.read j x (a v) := by
  rw [(coordinates P Q).read_eq (i := (i,j)) ⟨hi,hj⟩]
  change asMatrix (pack r s (express P Q i j x a)) *ᵥ _ = _
  rw [pack_apply,express_apply,P.write_read hi]

def frame (i : P.I) (j : Q.I) :
    OperatorFrame P.predicate Q.predicate (bundle P Q).data.predicate
      (act (V := V) (W := W)) (P.U i ⊓ Q.U j) r s where
  e := shrinkChart inf_le_left (P.basis i)
  f := shrinkChart inf_le_right (Q.basis j)
  g := (bundle P Q).data.basis (i,j)
  coord _ h := evaluation P Q (i := i) (j := j) h.1 h.2

def family : Operators P.predicate Q.predicate (bundle P Q).data.predicate
    (act (V := V) (W := W)) where
  patch x := P.U (P.cover x).choose ⊓ Q.U (Q.cover x).choose
  mem x := ⟨(P.cover x).choose_spec,(Q.cover x).choose_spec⟩
  srcRank _ := r
  dstRank _ := s
  basis x := frame P Q (P.cover x).choose (Q.cover x).choose

def iso : (bundle P Q).sheaf ≅ homSheaf P.sheaf Q.sheaf :=
  (family P Q).iso

theorem iso_apply {T U : Opens X} (a : sec (bundle P Q).sheaf U)
    (h : T ≤ U) (v : sec P.sheaf T) (y : T) :
    Q.predicate.ev (atOpen ((iso P Q).hom.val.app (Opposite.op U) a) h v) y =
      act (V := V) (W := W) y.val ((bundle P Q).data.predicate.ev a ⟨y.val,h y.property⟩)
        (P.predicate.ev v y) :=
  (family P Q).iso_apply a h v y

end HomBundle

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
