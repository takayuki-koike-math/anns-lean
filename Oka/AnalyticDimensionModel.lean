module

public import Oka.AnalyticDimensionGerm
public import Oka.NormalizeOutside
public import Oka.NormalizeExists

/-! The reduced germ ring of an analytic subset in an abstract space agrees with its ambient analytic model. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {Z : Set V} {u : X → V} {v : V → X}

variable (m : Normalize.Model A Z u v p)

abbrev part (Z : Set V) (v : V → X) (E : Set X) := Z ∩ v ⁻¹' E

omit [TopologicalSpace X] in
theorem part_le (Z : Set V) (v : V → X) (E : Set X) (q : V) :
    Third.ideal Z q ≤ Third.ideal (part Z v E) q :=
  Third.ideal_anti (Eventually.of_forall fun _ hz => hz.1)

def modelMap (m : Normalize.Model A Z u v p) (E : Set X) :
    baseStalk A p →+* Third.LocalRing (part Z v E) (u p) :=
  (Ideal.Quotient.factor (part_le Z v E (u p))).comp m.baseEquiv.toRingHom

theorem model_surjective (E : Set X) : Function.Surjective (modelMap m E) :=
  (Ideal.Quotient.factor_surjective (part_le Z v E (u p))).comp m.baseEquiv.surjective

theorem model_kernel (E : Set X) : RingHom.ker (modelMap m E) = vanishing A E p := by
  ext r
  obtain ⟨U,_,hp,s,rfl⟩ := StalkRing.repr r (show p ∈ (⊤ : Opens X) from trivial)
  obtain ⟨g,hg,e⟩ := Third.residue_surj (m.baseEquiv (germ A.R hp s))
  have l : g =ᶠ[𝓝[Z] (u p)] sectionFn A U s ∘ v := by
    apply Germ.coe_eq.mp
    rw [← Third.realize_apply Z hg,e,m.base_germ]
  rw [RingHom.mem_ker,vanishes_iff (from_section hp s)]
  unfold modelMap
  rw [RingHom.comp_apply]
  change Ideal.Quotient.factor (part_le Z v E (u p)) (m.baseEquiv (germ A.R hp s)) = 0 ↔ _
  rw [← e]
  change Third.residue (part Z v E) (u p) (germAt g (u p) hg) = 0 ↔ _
  rw [Third.residue_zero]
  constructor
  · intro h
    filter_upwards [m.atPoint.cont.eventually h,m.forward.eventually l,m] with y hy hl k t
    have w : u y ∈ part Z v E := ⟨k.mem,show v (u y) ∈ E from k.left.symm ▸ t⟩
    exact (congrArg (sectionFn A U s) k.left.symm).trans (hl.symm.trans (hy w))
  intro h
  have z : ∀ᶠ y in 𝓝[Z] (u p), v y ∈ E → sectionFn A U s (v y) = 0 :=
    m.atPoint.back.eventually h
  filter_upwards [eventually_nhdsWithin_iff.mp l,eventually_nhdsWithin_iff.mp z]
    with y hy h' t using (hy t.1).trans (h' t.1 t.2)

def modelEquiv (m : Normalize.Model A Z u v p) (E : Set X) :
    germRing A E p ≃+* Third.LocalRing (part Z v E) (u p) :=
  (Ideal.quotEquivOfEq (model_kernel m E).symm).trans
    (RingHom.quotientKerEquivOfSurjective (model_surjective m E))

include m

theorem dimension_model (E : Set X) :
    localDim A E p = dim (part Z v E) (u p) :=
  ringKrullDim_eq_of_ringEquiv (modelEquiv m E)

theorem part_analytic (h : AnalyticSubset A E) : Second.AnalyticSetAt (part Z v E) (u p) := by
  apply Third.analytic_congr (m.outside_analytic h)
  exact Eventually.of_forall fun y => by simp only [Normalize.outside,part,Set.mem_sdiff,mem_ofPred_eq,mem_inter_iff,mem_preimage]; tauto
end Oka.Grauert.AnalyticDimension
