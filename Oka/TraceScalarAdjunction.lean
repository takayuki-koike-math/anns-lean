module

public import Oka.TraceScalarSections

/-! Multiplication on the topological inverse image by a section on an arbitrary neighbourhood, via the sheaf adjunction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceScalar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan CompactTrace
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V W D : Opens X} {Z : Set X}
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable (i : Z ⊆ D) (a : Coeff R D)

open ClosedSupport

variable {F : AbSheaf X} {L : AbSheaf Z}

theorem hom_apply (v : CompactTrace.inv Z F ⟶ L) (V : Opens X) (s : ASec F V) :
    aa (((adjunction (incl Z)).homEquiv F L) v) V s =
      aa v (tr Z V) (onSec Z F V s) := by
  rw [Adjunction.homEquiv_apply]
  unfold onSec
  rw [unit_eq]
  rfl

theorem hom_ext {v w : CompactTrace.inv Z F ⟶ L}
    (h : ∀ (U : Opens X) (s : ASec F U),
      aa v (tr Z U) (onSec Z F U s) = aa w (tr Z U) (onSec Z F U s)) :
    v = w := by
  apply ((adjunction (incl Z)).homEquiv F L).injective
  ext U s
  exact (hom_apply v U.unop s).trans ((h _ s).trans (hom_apply w U.unop s).symm)

def ambient : under M ⟶ (directAb (incl Z)).obj (CompactTrace.inv Z (under M)) where
  hom := {
    app U := AddCommGrpCat.ofHom (X := (under M).obj.obj U)
      (Y := (CompactTrace.inv Z (under M)).obj.obj (op (tr Z U.unop))) (onOpen M i a U.unop)
    naturality := by
      intro U V j
      ext s
      exact onOpen_res M i a j.unop.le s }

def actionOn : CompactTrace.inv Z (under M) ⟶ CompactTrace.inv Z (under M) :=
  ((adjunction (incl Z)).homEquiv _ _).symm (ambient M i a)

theorem apply_onSec (V : Opens X) (s : Sec M V) :
    aa (actionOn M i a) (tr Z V) (onSec Z (under M) V s) = onOpen M i a V s := by
  refine (hom_apply (actionOn M i a) V s).symm.trans ?_
  rw [actionOn,Equiv.apply_symm_apply]
  rfl

theorem apply_small (j : V ≤ D) (s : Sec M V) :
    aa (actionOn M i a) (tr Z V) (onSec Z (under M) V s) =
      onSec Z (under M) V (ρ R j a • s) :=
  (apply_onSec M i a V s).trans (onOpen_small M i a j s)
end Oka.Grauert.TraceScalar
