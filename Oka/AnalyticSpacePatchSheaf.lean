module

public import Oka.AnalyticSpacePatchRing

/-! The sheaf of compatible germs on the product topology, with its chart evaluations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian


namespace ProductPatch
variable {W X Y Z : AnalyticSpace}
variable {C D E : ProductPatch X Z} {P Q : Opens (X × Z)}
variable {i j : X × Z}

def restrict (l : Q ⟶ P) : sections P →+* sections Q where
  toFun s := ⟨fun x => s.val ⟨x.val,l.le x.property⟩,
    (predicate X Z).res l s.val s.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def presheaf (X Z : AnalyticSpace) : (Opens (X × Z))ᵒᵖ ⥤ RingCat where
  obj P := RingCat.of (sections P.unop)
  map l := RingCat.ofHom (restrict l.unop)
  map_id _ := by apply RingCat.hom_ext; exact RingHom.ext fun _ => rfl
  map_comp _ _ := by apply RingCat.hom_ext; exact RingHom.ext fun _ => rfl

def sheaf (X Z : AnalyticSpace) : TopCat.Sheaf RingCat (TopCat.of (X × Z)) :=
  ⟨presheaf X Z,by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat)
      (X := TopCat.of (X × Z)) (presheaf X Z)).mpr
    exact (TopCat.subsheafToTypes (predicate X Z)).property⟩

def atChart (i : X × Z) (x : (chart i).region P) :
    Coeff (sheaf X Z) P →+* (chart i).source.LocalRing x.val where
  toFun s := component (show sections P from s).val i x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem at_res (l : Q ≤ P) (i : X × Z) (x : (chart i).region Q)
    (s : Coeff (sheaf X Z) P) :
    atChart i x (ρ (sheaf X Z) l s) = atChart i (⟨x.val,l x.property⟩ : (chart i).region P) s := rfl

theorem ext {s t : Coeff (sheaf X Z) P} (e : ∀ i (x : (chart i).region P),
    atChart i x s = atChart i x t) : s = t := by
  change (show sections P from s) = (show sections P from t)
  apply Subtype.ext
  funext p a
  obtain ⟨p,h⟩ := p
  obtain ⟨i,x,k⟩ := a
  change (chart i).base x = p at k
  subst p
  exact e i ⟨x,h⟩

theorem comm (s t : Coeff (sheaf X Z) P) : s * t = t * s := by
  apply ext
  intro i x
  rw [map_mul,map_mul,mul_comm]
end ProductPatch
end Oka.Grauert.AnalyticSpace
