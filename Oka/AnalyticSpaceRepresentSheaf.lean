module

public import Oka.AnalyticSpaceRepresentRing

/-! The sheaf of rings on the space of points and evaluation at an arbitrary chart germ. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace Problem.Cover
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {F : Problem Y}
variable (c : Cover F) {P Q : Opens (Points F)} {i j : Y}

def restrict (l : Q ⟶ P) : sections c P →+* sections c Q where
  toFun s := ⟨fun x => s.val ⟨x.val,l.le x.property⟩,
    (predicate c).res l s.val s.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def presheaf : (Opens (Points F))ᵒᵖ ⥤ RingCat where
  obj P := RingCat.of (sections c P.unop)
  map l := RingCat.ofHom (restrict c l.unop)
  map_id _ := by apply RingCat.hom_ext; exact RingHom.ext fun _ => rfl
  map_comp _ _ := by apply RingCat.hom_ext; exact RingHom.ext fun _ => rfl

def sheaf : TopCat.Sheaf RingCat (TopCat.of (Points F)) :=
  ⟨presheaf c,by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat)
      (X := TopCat.of (Points F)) (presheaf c)).mpr
    exact (TopCat.subsheafToTypes (predicate c)).property⟩

def atChart (i : Y) (x : (c.chart i).area P) :
    Coeff (sheaf c) P →+* (c.chart i).source.LocalRing x.val where
  toFun s := component (show sections c P from s).val i x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable {c}

theorem at_res (l : Q ≤ P) (i : Y) (x : (c.chart i).area Q)
    (s : Coeff (sheaf c) P) :
    atChart c i x (ρ (sheaf c) l s) = atChart c i (⟨x.val,l x.property⟩ : (c.chart i).area P) s := rfl

theorem ext {s t : Coeff (sheaf c) P} (e : ∀ i (x : (c.chart i).area P),
    atChart c i x s = atChart c i x t) : s = t := by
  change (show sections c P from s) = (show sections c P from t)
  apply Subtype.ext
  funext p a
  obtain ⟨p,h⟩ := p
  obtain ⟨i,x,k⟩ := a
  change (c.chart i).base x = p at k
  subst p
  exact e i ⟨x,h⟩

theorem comm (s t : Coeff (sheaf c) P) : s * t = t * s := by
  apply ext
  intro i x
  rw [map_mul,map_mul,mul_comm]
end Problem.Cover
end Oka.Grauert.AnalyticSpace
