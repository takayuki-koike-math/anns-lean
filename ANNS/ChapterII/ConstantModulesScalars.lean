module

public import ANNS.ChapterII.ConstantModulesEquivalence

/-! # ANNS II.3.58, II.3.66. Local bijectivity for actual integer and complex valued sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.ConstantRing

universe u
open FunctionRegularity
open Filter Topology
variable (X : TopCat.{u}) {A : Type u} [Ring A] (j : A →+* ℂ) (B : Subring ℂ) (h : j.range = B)

def scalar (U : Opens X) : A →+* (localValues X B).ring U where
  toFun a := ⟨fun _ ↦ j a, (localValues X B).constant_mem _ _ (fun _ ↦
    ⟨h ▸ (show j a ∈ j.range from ⟨a,rfl⟩), Eventually.of_forall fun _ ↦ rfl⟩)⟩
  map_zero' := Subtype.ext (funext fun _ ↦ j.map_zero)
  map_one' := Subtype.ext (funext fun _ ↦ j.map_one)
  map_mul' a b := Subtype.ext (funext fun _ ↦ j.map_mul a b)
  map_add' a b := Subtype.ext (funext fun _ ↦ j.map_add a b)

def constantMap : constRing X A ⟶ (localValues X B).sheaf.obj where
  app U := RingCat.ofHom (scalar X j B h U.unop)
  naturality _ _ _ := rfl

theorem locallyInjective (hj : Function.Injective j) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) (constantMap X j B h) := by
  constructor
  intro U a b e x hx
  have eq : a = b := hj (congrArg (fun t : (localValues X B).ring U.unop ↦ t.val ⟨x,hx⟩) e)
  subst b
  exact ⟨U.unop,𝟙 _,rfl,hx⟩

instance locallySurjective :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) (constantMap X j B h) := by
  constructor
  intro U s x hx
  let t : (localValues X B).ring U := s
  obtain ⟨V,hv,i,f,hf⟩ :=
    (show (localValues X B).represents.sheafify.pred t.val from t.property) ⟨x,hx⟩
  have hj : f x ∈ j.range := h.symm ▸ (show f x ∈ B from (hf ⟨x,hv⟩).1.1)
  obtain ⟨a,ha⟩ := hj
  have hh : ∀ᶠ y in 𝓝 x, f y = f x := (hf ⟨x,hv⟩).1.2
  obtain ⟨W,hw,ho,hxw⟩ := mem_nhds_iff.mp hh
  refine ⟨V ⊓ ⟨W,ho⟩,homOfLE (inf_le_left.trans i.le),⟨a,?_⟩,hv,hxw⟩
  apply Subtype.ext
  funext y
  exact ha.trans ((hw y.property.2).symm.trans (hf ⟨y.val,y.property.1⟩).2)

def scalarEquivalence (hj : Function.Injective j) :
    SheafOfModules.{u} (localValues X B).sheaf ≌ modules X A := by
  letI := locallyInjective X j B h hj
  exact equivalence (constantMap X j B h)

end ANNS.ChapterII.SheafModules.ConstantRing
