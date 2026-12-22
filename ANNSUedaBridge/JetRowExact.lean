module

public import ANNSUedaBridge.JetRow

/-! # ANNS IV.2.28. The locally liftable sequence of additive sheaves is short exact. -/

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

variable {W : AbSheaf (TopCat.of Y)} (u : W ⟶ P.sheaf) (hu : u ≫ P.map Q f hf = 0)

def into (heq : u ≫ P.map Q f hf = 0) (U : (Opens Y)ᵒᵖ) : W.obj.obj U →+ (P.kernel f).group U.unop where
  toFun a :=
    let v : P.group U.unop := u.hom.app U a
    ⟨v.val,v.property,fun p => by
      have he := congrArg (fun k : W ⟶ Q.sheaf => k.hom.app U a) heq
      exact congrArg (fun b : Q.group U.unop => b.val p) he⟩
  map_zero' := Subtype.ext (congrArg (fun a : P.group U.unop => a.val) (map_zero (u.hom.app U).hom))
  map_add' x y := Subtype.ext (congrArg (fun a : P.group U.unop => a.val) (map_add (u.hom.app U).hom x y))

def kernelLift (heq : u ≫ P.map Q f hf = 0) : W ⟶ (P.kernel f).sheaf where
  hom :=
    { app := fun U => AddCommGrpCat.ofHom (into f hf u heq U)
      naturality := by
        intro U V i
        ext a : 2
        exact Subtype.ext (congrArg (fun b : P.group V.unop => b.val)
          (ConcreteCategory.congr_hom (u.hom.naturality i) a)) }

theorem kernel_fac : kernelLift f hf u hu ≫ inc P f = u := by
  ext U a : 5
  rfl

theorem short (l : Coeff.LocalLift P Q f) : (row f hf).ShortExact := by
  let _ := inc_mono f P
  have h := KernelFork.IsLimit.ofι' (inc P f) (vanishes f hf)
    (fun u hu => ⟨kernelLift f hf u hu,kernel_fac f hf u hu⟩)
  obtain ⟨e,j⟩ := (row f hf).exact_and_mono_f_iff_f_is_kernel.mpr ⟨h⟩
  exact ShortComplex.ShortExact.mk' e j (local_epi f hf l)

end JetSystem
end
end ANNS.ChapterIV.JetTopology
