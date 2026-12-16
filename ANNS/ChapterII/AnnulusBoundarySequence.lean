module

public import ANNS.ChapterII.AnnulusBoundaryLift
public import ANNS.ChapterII.ExponentialNotSurjective
public import ANNS.ChapterII.ContinuousChernClass
public import ANNS.ChapterII.CechFirstGlobal

/-! # Exercise II.2. The holomorphic exponential sequence and its actual derived boundary -/

@[expose] public section
noncomputable section

open ANNS.LineClass ANNS.AlgebraicTopology unitInterval CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite
namespace ANNS.ChapterII.AnnularExponential

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext

theorem int_holomorphic {U : Opens base} {f : U → ℤ} (hf : IsLocallyConstant f) :
    additive.pred ((Int.castAddHom ℂ) ∘ f) := by
  intro x
  let s := f ⁻¹' {f x}
  have hs : IsOpen s := IsLocallyConstant.iff_isOpen_fiber.mp hf (f x)
  let V : Opens base := ⟨Subtype.val '' s,U.isOpen.isOpenMap_subtypeVal _ hs⟩
  have hv : V ≤ U := by rintro _ ⟨y,_,rfl⟩; exact y.property
  let i := homOfLE hv
  refine ⟨V,⟨x,rfl,rfl⟩,i,fun _ ↦ (f x : ℂ),fun y ↦ ⟨differentiableAt_const _,?_⟩⟩
  obtain ⟨w,hw,he⟩ := y.property
  have e : w = (⟨y.val,hv y.property⟩ : U) := Subtype.ext he
  exact congrArg (Int.castAddHom ℂ) ((show f w = f x from hw).symm.trans (congrArg f e))

def inclusion : GX base ℤ ⟶ additive.sheaf :=
  (locallyConstant base ℤ).map additive (Int.castAddHom ℂ) int_holomorphic

def sequence : ShortComplex (AbSheaf base) :=
  ShortComplex.mk inclusion exponential (by
    ext U x
    apply Subtype.ext
    funext p
    exact congrArg Additive.ofMul (exp_int (x.val p)))

theorem sequence_exact : sequence.ShortExact := by
  have h := Transition.exact_of_sections sequence (by
    intro U x y h
    apply Subtype.ext
    funext p
    exact Int.cast_injective (α := ℂ) (congrArg
      (fun z : additive.group U.unop ↦ z.val p) h)) (by
    intro U y hy
    let z := Difference.integerPart ∘ y.val
    have hz : ((↑) : ℤ → ℂ) ∘ z = y.val := by
      funext p
      have he := congrArg (fun v : units.group U.unop ↦ v.val p) hy
      exact Difference.integerPart_eq (congrArg Additive.toMul he)
    have hc : Continuous z := Complex.isClosedEmbedding_intCast.isInducing.continuous_iff.mpr
      (hz.symm ▸ continuous_scalar y)
    exact ⟨⟨z,fun _ ↦ (isOpen_discrete _).preimage hc⟩,Subtype.ext hz⟩)
  exact ShortComplex.ShortExact.mk' h.1 h.2 exponential_epi

theorem continuous_units {U : Opens base} (s : units.group U) : Continuous s.val := by
  apply (TopCat.continuousLocal base UnitsAdd).locality
  intro x
  obtain ⟨V,hv,i,b,hb⟩ := local_log s x
  refine ⟨V,hv,i,?_⟩
  exact (show expHom ∘ b.val = (fun y : V ↦ s.val ⟨y.val,i.le y.property⟩) from funext hb) ▸
    (show Continuous expHom from continuous_Exp).comp (continuous_scalar b)

def forgetUnits : units.sheaf ⟶ ExponentialSequence.units base :=
  units.map (ExponentialSequence.continuousValues base UnitsAdd) (AddMonoidHom.id UnitsAdd)
    (fun hf ↦ continuous_units ⟨_,hf⟩)

def forgetScalars : additive.sheaf ⟶ ExponentialSequence.scalars base :=
  additive.map (ExponentialSequence.continuousValues base ℂ) (AddMonoidHom.id ℂ)
    (fun hf ↦ continuous_scalar ⟨_,hf⟩)

def forget : sequence ⟶ ExponentialSequence.sequence base :=
  ShortComplex.homMk (𝟙 (GX base ℤ)) forgetScalars forgetUnits rfl rfl

abbrev ZH := Hs (GX base ℤ) 1
abbrev CU := S (ExponentialSequence.units base).obj ⊤
abbrev HU := S units.sheaf.obj ⊤

def delta : HU →+ ZH :=
  (Sheaf.H.δ sequence_exact 0 1 rfl).comp
    (Sheaf.H.equiv₀ units.sheaf (isTerminalTop (α := Opens base))).symm.toAddMonoidHom

def deltaC : CU →+ ZH :=
  (Sheaf.H.δ (ExponentialSequence.sequence_exact base) 0 1 rfl).comp
    (Sheaf.H.equiv₀ (ExponentialSequence.units base)
      (isTerminalTop (α := Opens base))).symm.toAddMonoidHom

theorem delta_forget (f : HU) : deltaC (forgetUnits.hom.app (op ⊤) f) = delta f := by
  have h := Sheaf.H.δ_naturality 0 1 rfl sequence_exact (ExponentialSequence.sequence_exact base)
    forget ((Sheaf.H.equiv₀ units.sheaf (isTerminalTop (α := Opens base))).symm f)
  refine Eq.trans ?_ (h.trans (Comparison.map_id _))
  exact congrArg (Sheaf.H.δ (ExponentialSequence.sequence_exact base) 0 1 rfl)
    (Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens base)) forgetUnits f).symm

theorem coordinate_nonzero : delta coordinate ≠ 0 := by
  intro h
  obtain ⟨g,hg⟩ := Sheaf.H.longSequence_equiv₀_exact₃ sequence_exact
    (isTerminalTop (α := Opens base)) coordinate h
  exact no_preimage g hg

end ANNS.ChapterII.AnnularExponential
