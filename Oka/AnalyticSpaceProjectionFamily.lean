module

public import Oka.AnalyticSpaceProjectionMultiply
public import Oka.SplitExtensionBijection

/-! Discontinuous sections commute with finite direct images, including the case of empty fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor


namespace Projection
variable {W X Y Z : AnalyticSpace} {U V : Opens Y} (f : X ⟶ Y)
variable {N N' : SheafOfModules.{0} Y.R}
variable {L L' M M' P P' : SheafOfModules.{0} X.R}
variable (v : N ⟶ push f.lift.σ M)

theorem value_eq (p : Y) (x : Fiber f.base p) (s : G Y.scalars N p) :
    FibreStalk.toFibre f.lift.σ Y.scalars X.scalars M (RingHom.ext f.constants) p
      (morph Y.scalars p v s) x =
    Ringed.stalkMap f.lift.σ Y.scalars X.scalars x.val v
      (show G Y.scalars N (f.base x.val) from x.property.symm ▸ s) := by
  rcases x with ⟨x,h⟩
  change f.base x = p at h
  subst p
  obtain ⟨U,_,h,t,rfl⟩ := ComplexStalk.repr s (show f.base x ∈ (⊤ : Opens Y) from trivial)
  rw [morph_germ,FibreStalk.germ_formula,Ringed.on_germ]

def familyEquiv (e : FiniteOver f.base) [IsIso v] (p : Y) :
    G Y.scalars N p ≃ₗ[ℂ] (∀ x : Fiber f.base p, G X.scalars M x.val) :=
  (FibreStalk.via Y.scalars p (asIso v)).trans
    (FibreStalk.equivalence f.lift.σ Y.scalars X.scalars M (RingHom.ext f.constants) e p)

theorem family_formula (e : FiniteOver f.base) [IsIso v]
    (s : Sec (Godement.sheaf Y.scalars N) U) (p : U) (x : Fiber f.base p.val) :
    familyEquiv f v e p.val (Godement.sections Y.scalars N U s p) x =
      Godement.sections X.scalars M (pre f.base U)
        (upstairs f.lift.σ _ U (action (Ringed.discontinuous f.lift.σ Y.scalars X.scalars v) U s))
        (Fibres.atFibre p.property x) := by
  rcases p with ⟨p,hp⟩
  rcases x with ⟨x,hx⟩
  change f.base x = p at hx
  subst p
  exact value_eq f v (f.base x) ⟨x,rfl⟩ (Godement.sections Y.scalars N U s ⟨f.base x,hp⟩)

theorem discontinuous_iso (e : FiniteOver f.base) [IsIso v] :
    IsIso (Ringed.discontinuous f.lift.σ Y.scalars X.scalars v) := by
  apply (SplitExtension.module_iso_iff _).mpr
  intro U
  constructor
  · intro s t h
    apply (Godement.sections Y.scalars N U).injective
    funext p
    apply (familyEquiv f v e p.val).injective
    funext x
    rw [family_formula,family_formula,h]
  · intro t
    let w := Godement.sections X.scalars M (pre f.base U) (upstairs f.lift.σ _ U t)
    let s := (Godement.sections Y.scalars N U).symm fun p =>
      (familyEquiv f v e p.val).symm fun x => w (Fibres.atFibre p.property x)
    refine ⟨s,?_⟩
    apply (upstairs f.lift.σ _ U).injective
    apply (Godement.sections X.scalars M _).injective
    funext x
    let p : U := ⟨f.base x.val,x.property⟩
    let a : Fiber f.base p.val := ⟨x.val,rfl⟩
    exact (family_formula f v e s p a).symm.trans (congrFun
      ((familyEquiv f v e p.val).apply_symm_apply (fun y => w (Fibres.atFibre p.property y))) a)
end Projection
end Oka.Grauert.AnalyticSpace
