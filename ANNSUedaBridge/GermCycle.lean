module

public import ANNSUedaBridge.GermCoefficients

/-! # ANNS IV.6.8. Passage to derived sheaf cohomology using II.3.79. -/

@[expose] public section
open Set Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
namespace ANNS.ChapterIV.GermCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
attribute [local instance] has_ext
variable {Y : Type} [TopologicalSpace Y]
    {E B : Y → Type} [∀ p, AddCommGroup (E p)] [∀ p, AddCommGroup (B p)]
    {I J K : Type}

/-- A Čech cocycle with actual local sections of the specified abelian sheaf. -/
structure Cycle (P : Coeff E) (U : I → Opens Y) where
  total : iSup U = ⊤
  val : ∀ i j p, p ∈ U i → p ∈ U j → E p
  regular : ∀ i j, P.pred (U := U i ⊓ U j)
    (fun p => val i j p.val p.property.1 p.property.2)
  add : ∀ i j k p (hi : p ∈ U i) (hj : p ∈ U j) (hk : p ∈ U k),
    val i j p hi hj + val j k p hj hk = val i k p hi hk

namespace Cycle
variable {P : Coeff E} {Q : Coeff B} {U : I → Opens Y} {V : J → Opens Y}
    (c : Cycle P U)

def edges : A P.sheaf U 1 := fun t =>
  ⟨fun p => c.val (t 0) (t 1) p.val (p.property 0) (p.property 1),
    P.res (homOfLE (show meet U t ≤ U (t 0) ⊓ U (t 1) from
      fun _ h => ⟨h 0,h 1⟩)) _ (c.regular (t 0) (t 1))⟩

theorem closed : d P.sheaf U 1 c.edges = 0 := by
  funext t
  unfold d
  rw [coboundary_apply,Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 from rfl,pow_zero,pow_one,
    neg_one_sq,one_smul,neg_smul]
  apply Subtype.ext
  funext p
  change c.val (t 1) (t 2) p.val (p.property 1) (p.property 2) +
    -c.val (t 0) (t 2) p.val (p.property 0) (p.property 2) +
    c.val (t 0) (t 1) p.val (p.property 0) (p.property 1) = 0
  rw [← c.add (t 0) (t 1) (t 2) p.val (p.property 0) (p.property 1) (p.property 2)]
  abel

def cohomology : P.HOne := kappa P.sheaf 1 c.total (cl c.edges c.closed)

theorem zero_iff_boundary : c.cohomology = 0 ↔
    ∃ b : A P.sheaf U 0, d P.sheaf U 0 b = c.edges := by
  unfold cohomology
  rw [← map_zero (kappa P.sheaf 1 c.total),
    (degree_one_inj P.sheaf c.total).eq_iff,cl_zero_iff]

end Cycle

end
end ANNS.ChapterIV.GermCohomology
