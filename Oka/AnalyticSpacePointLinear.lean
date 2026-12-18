module

public import Oka.AnalyticSpacePoint
public import Oka.AnalyticSpaceTensorAt
public import Oka.GodementEmbedding

/-! Linear maps on the single complex stalk lift uniquely to module maps over the analytic point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule


namespace PointModule
variable {M N P : SheafOfModules.{0} pt.R}

theorem full_insert (X : AnalyticSpace) [Subsingleton X] (L : SheafOfModules.{0} X.R) :
    IsIso (Godement.insert X.scalars L) := by
  have : Epi (Godement.insert X.scalars L) := by
    apply epi_of_lifts
    intro U s x hx
    obtain ⟨V,i,h,t,e⟩ := ComplexStalk.repr
      (Godement.sections X.scalars L U s ⟨x,hx⟩) hx
    refine ⟨V,i,h,t,?_⟩
    apply (Godement.sections X.scalars L V).injective
    funext y
    rw [Subsingleton.elim y (⟨x,h⟩ : V)]
    exact e
  exact isIso_of_mono_of_epi _

def linear (p : pt) (u : G pt.scalars M p →ₗ[ℂ] G pt.scalars N p) :
    PointFamily.linearAt pt.scalars M (Ringed.atModule pt.scalars N) p := by
  let _ := structureAt pt.scalars M p
  refine { toFun := u, map_add' := map_add u, map_smul' := ?_ }
  intro r z
  obtain ⟨a,rfl⟩ := pt_scalar p r
  change u (act (StalkModule.constants pt.scalars p a) z) = act (StalkModule.constants pt.scalars p a) (u z)
  rw [constant_action,constant_action,map_smul]

def family (u : ∀ p, G pt.scalars M p →ₗ[ℂ] G pt.scalars N p) :
    M ⟶ Godement.sheaf pt.scalars N :=
  PointFamily.assign pt.scalars (Ringed.atModule pt.scalars N) fun p => linear p (u p)

def fromFamily (u : ∀ p, G pt.scalars M p →ₗ[ℂ] G pt.scalars N p) : M ⟶ N :=
  let _ := full_insert pt N
  family u ≫ inv (Godement.insert pt.scalars N)

theorem fromFamily_insert (u : ∀ p, G pt.scalars M p →ₗ[ℂ] G pt.scalars N p) :
    fromFamily u ≫ Godement.insert pt.scalars N = family u := by
  let _ := full_insert pt N
  unfold fromFamily
  rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

theorem fromFamily_apply (u : ∀ p, G pt.scalars M p →ₗ[ℂ] G pt.scalars N p) (p : pt)
    (z : G pt.scalars M p) : morph pt.scalars p (fromFamily u) z = u p z := by
  obtain ⟨U,_,h,s,rfl⟩ := ComplexStalk.repr z (show p ∈ (⊤ : Opens pt) from trivial)
  rw [morph_germ]
  exact congrArg (fun a => Godement.sections pt.scalars N U (action a U s) ⟨p,h⟩)
    (fromFamily_insert u)

theorem ext (p : pt) {a b : M ⟶ N} (h : ∀ z, morph pt.scalars p a z = morph pt.scalars p b z) :
    a = b := by
  ext U s
  apply Godement.injective pt.scalars N _
  funext x
  rcases x with ⟨x,hx⟩
  have e := Subsingleton.elim p x
  subst p
  have d := h (ComplexStalk.germ pt.scalars M hx s)
  rw [morph_germ,morph_germ] at d
  exact d
end PointModule
end Oka.Grauert.AnalyticSpace
