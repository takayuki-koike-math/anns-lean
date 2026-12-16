module

public import ANNS.ChapterII.HolomorphicAdditiveSheaf
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Topology.Sheaves.LocallySurjective
public import ANNS.ChapterII.SheafModuleCriteria

/-! # ANNS Exercise II.2. Normalized exponential and a holomorphic local right inverse -/

@[expose] public section
noncomputable section

open ANNS.LineClass ANNS.AlgebraicTopology unitInterval CategoryTheory TopologicalSpace Opposite

namespace ANNS.ChapterII

namespace AnnularExponential

def expHom : ℂ →+ UnitsAdd where
  toFun z := Additive.ofMul (Exp z)
  map_zero' := congrArg Additive.ofMul exp_zero
  map_add' z w := congrArg Additive.ofMul (exp_add z w)

theorem exp_holomorphic {U : Opens base} {f : U → ℂ} (hf : additive.pred f) :
    units.pred (expHom ∘ f) := by
  intro x
  obtain ⟨V,hx,i,g,hg⟩ := hf x
  refine ⟨V,hx,i,fun z ↦ Complex.exp (g z * period),fun y ↦ ?_⟩
  obtain ⟨hd,he⟩ := hg y
  refine ⟨(hd.mul_const period).cexp,?_⟩
  dsimp only
  rw [he]
  rfl

def exponential : additive.sheaf ⟶ units.sheaf :=
  additive.map units expHom exp_holomorphic

def logAt (a z : ℂ) := (Complex.log (z / a) + Complex.log a) / period

theorem logAt_apply {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) :
    unitValue (expHom (logAt a z)) = z := by
  change Complex.exp ((_ + _) / period * period) = _
  rw [div_mul_cancel₀ _ period_ne, Complex.exp_add, Complex.exp_log (div_ne_zero hz ha),
    Complex.exp_log ha, div_mul_cancel₀ _ ha]

theorem holomorphic_logAt {a : ℂ} {g : ℂ → ℂ} {z : ℂ}
    (hd : DifferentiableAt ℂ g z) (hs : g z / a ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun w ↦ logAt a (g w)) z :=
  (((hd.div_const a).clog hs).add_const _).div_const _

set_option maxHeartbeats 700000 in
theorem local_log {U : Opens base} (f : units.group U) (x : U) :
    ∃ (V : Opens base) (_ : x.val ∈ V) (i : V ⟶ U) (s : additive.group V),
      ∀ y : V, expHom (s.val y) = f.val ⟨y.val,i.le y.property⟩ := by
  obtain ⟨W,hx,i,g,hg⟩ := f.property x
  let w : W := ⟨x.val,hx⟩
  let a := g (point w)
  have ha : a ≠ 0 := by
    unfold a
    rw [(hg w).2]
    exact (f.val ⟨w.val,i.le w.property⟩).toMul.ne_zero
  have hs : g (point w) / a ∈ Complex.slitPlane := by
    rw [show g (point w) = a from rfl,div_self ha]
    exact Complex.one_mem_slitPlane
  obtain ⟨D,hD,ho,hz⟩ := mem_nhds_iff.mp
    (((hg w).1.continuousAt.div_const a) (Complex.isOpen_slitPlane.mem_nhds hs))
  let V : Opens base := W ⊓ ⟨Subtype.val ⁻¹' D, ho.preimage continuous_subtypeVal⟩
  let j : V ⟶ W := homOfLE inf_le_left
  let s : V → ℂ := fun y ↦ logAt a (g (point y))
  have ht : scalar.pred s := ⟨fun z ↦ logAt a (g z),fun y ↦
    ⟨holomorphic_logAt (hg ⟨y.val,y.property.1⟩).1 (hD y.property.2),rfl⟩⟩
  refine ⟨V,⟨hx,hz⟩,j ≫ i,⟨s,TopCat.PrelocalPredicate.sheafifyOf ht⟩,fun y ↦ ?_⟩
  apply Additive.toMul.injective
  apply Units.ext
  change unitValue (expHom (logAt a (g (point (U := W) ⟨y.val,y.property.1⟩)))) = unitValue (f.val ⟨y.val,i.le y.property.1⟩)
  rw [(hg ⟨y.val,y.property.1⟩).2]
  exact logAt_apply ha (f.val ⟨y.val,i.le y.property.1⟩).toMul.ne_zero

theorem locally_surjective : TopCat.Presheaf.IsLocallySurjective exponential.hom := by
  apply (TopCat.Presheaf.isLocallySurjective_iff exponential.hom).mpr
  intro U f x hx
  obtain ⟨V,hv,i,s,h⟩ := local_log f ⟨x,hx⟩
  exact ⟨V,i.le,⟨s,Subtype.ext (funext h)⟩,hv⟩

theorem exponential_epi : Epi exponential :=
  (TopCat.Sheaf.isLocallySurjective_iff_epi exponential).mp locally_surjective

end AnnularExponential

end ANNS.ChapterII
