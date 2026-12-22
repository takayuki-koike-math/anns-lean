module

public import ANNSUedaBridge.CompletedRestriction
public import ANNSUedaBridge.LayerExact
public import ANNS.ChapterIII.CoherentOpenAcyclic

/-! # ANNS IV.2.28. Kernel and epimorphism for locally liftable quotient coefficients. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

open CategoryTheory Limits Opposite
open ANNS.ChapterIV.GermCohomology ANNS.ChapterII.OrderedCech
namespace JetSystem
variable {Y : Type} [TopologicalSpace Y] {E B : Y → Type}
    [∀ p,AddCommGroup (E p)] [∀ p,AddCommGroup (B p)]
    {P : Coeff E} {Q : Coeff B}
    (f : ∀ p,E p →+ B p) (hf : ∀ {U : Opens Y} {a : (p : U) → E p.val},
      P.pred a → Q.pred (fun p => f p.val (a p)))

def inc (P : Coeff E) (f : ∀ p,E p →+ B p) : (P.kernel f).sheaf ⟶ P.sheaf :=
  (P.kernel f).map P (fun _ => AddMonoidHom.id _) (fun h => h.1)

theorem inc_mono (P : Coeff E) : Mono (inc P f) := by
  constructor
  intro W u v h
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  have e := congrArg (fun k : W ⟶ P.sheaf => k.hom.app U a) h
  exact Subtype.ext (congrArg (fun b : P.group U.unop => b.val) e)

theorem vanishes : inc P f ≫ P.map Q f hf = 0 := by
  ext U a : 5
  change (P.applyHom Q f hf U.unop ⟨a.val,a.property.1⟩) = 0
  exact Subtype.ext (funext fun p => a.property.2 p)

def row : ShortComplex (AbSheaf (TopCat.of Y)) :=
  ShortComplex.mk (inc P f) (P.map Q f hf) (vanishes f hf)

theorem local_epi (l : Coeff.LocalLift P Q f) : Epi (P.map Q f hf) := by
  rw [← TopCat.Sheaf.isLocallySurjective_iff_epi,TopCat.Presheaf.isLocallySurjective_iff]
  intro U t x hx
  obtain ⟨V,hv,i,b,hb⟩ := l (W := U) t ⟨x,hx⟩
  exact ⟨V,i,⟨b,Subtype.ext (funext hb)⟩,hv⟩

end JetSystem
end
end ANNS.ChapterIV.JetTopology
