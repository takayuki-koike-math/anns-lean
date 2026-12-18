module

public import Oka.FunctionStalk
public import Oka.Reduced
public import Oka.SecondCoherence

/-! The reduced local ring is the stalk of the actual structure sheaf on the subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
open AnalyticSheaf

def realize (Z : Set V) (p : V) : LocalRing Z p →+* Germ (𝓝[Z] p) ℂ :=
  Ideal.Quotient.lift _ (onSubset Z p) fun _ h => h

theorem realize_apply (Z : Set V) {p : V} {f : V → ℂ} (hf : AnalyticAt ℂ f p) :
    realize Z p (residue Z p (germAt f p hf)) = (f : Germ (𝓝[Z] p) ℂ) := onSubset_germ hf

theorem realize_injective (Z : Set V) (p : V) : Function.Injective (realize Z p) := by
  intro x y
  obtain ⟨f,hf,rfl⟩ := residue_surj x
  obtain ⟨g,hg,rfl⟩ := residue_surj y
  rw [realize_apply,realize_apply,residue_eq,Germ.coe_eq]
  exact eventually_nhdsWithin_iff.mp

variable (D : Opens V) (Z : Set D)
local notation "R" => AnalyticSheaf.ringSheaf (E := V) D Z

def subsetValue (U : Opens D) (x : U) (hx : x.val.val ∈ ambientSubset D Z) :
    (R).obj.obj (op U) →+* ℂ where
  toFun s := (show Section (E := V) D Z U from s).val x ⟨(ambient_mem D Z x.val).mp hx⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem reduced_stalk [FiniteDimensional ℂ V] (p : D) :
    Nonempty (TopCat.Presheaf.stalk (C := RingCat.{0}) (X := TopCat.of D) (R).obj p ≃+*
      LocalRing (ambientSubset D Z) p.val) := by
  apply StalkModel.functions (D : Set V) (ambientSubset D Z) p (R).obj
    (Filter.Eventually.mono (show ∀ᶠ z in 𝓝 p.val, z ∈ D from D.isOpen.mem_nhds p.property)
      (fun _ hz _ => hz))
    (realize _ _) (realize_injective _ _)
    (subsetValue D Z)
  · intros; rfl
  · intro U s t he
    change (show Section (E := V) D Z U from s) = (show Section (E := V) D Z U from t)
    exact Subtype.ext (funext fun x => funext fun h => he x ((ambient_mem D Z x.val).mpr h.down))
  · intro U hp s
    obtain ⟨W,hW,i,A,hA⟩ := (show Section (E := V) D Z U from s).property ⟨p,hp⟩
    have ha := (holomorphic_iff_analytic A.isOpen).mp A.holomorphic _ (A.contains ⟨p,hW⟩)
    refine ⟨_,A.func,realize_apply _ ha,?_⟩
    filter_upwards [(ambientOpen D W).isOpen.mem_nhds ⟨p,hW,rfl⟩] with z hz
    obtain ⟨q,hq,rfl⟩ := hz
    rintro x hx he
    have hy : x = (⟨q,i.le hq⟩ : U) := Subtype.ext (Subtype.ext he)
    subst x
    exact congrFun (congrFun hA ⟨q,hq⟩) ⟨(ambient_mem D Z _).mp hx⟩
  · intro a
    obtain ⟨f,hf,rfl⟩ := residue_surj a
    obtain ⟨L,ha,ho,hp⟩ := mem_nhds_iff.mp hf.eventually_analyticAt
    let U : Opens D := ⟨Subtype.val ⁻¹' L,ho.preimage continuous_subtypeVal⟩
    let A : Representative (E := V) D U :=
      ⟨L,ho,fun x => x.property,f,(holomorphic_iff_analytic ho).mpr ha⟩
    exact ⟨U,hp,ofRepresentative Z A,f,realize_apply _ hf,fun _ _ => rfl⟩

end Oka.Third
