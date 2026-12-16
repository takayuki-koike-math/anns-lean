module

public import ANNS.ChapterII.AnnulusBoundaryGenerator

/-! # Exercise II.2. Applying the obstruction directly to a holomorphic function

The normalized exponential in the sequence and the unnormalized exponential
in the conclusion are related by the nonzero factor 2πi.
-/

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

def unitOfFunction (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f domain)
    (hn : ∀ z ∈ domain, f z ≠ 0) : HU := by
  let u (x : (⊤ : Opens base)) := Additive.ofMul (Units.mk0 (f (point x)) (hn _ x.val.property))
  have hu : unitRep.pred u :=
    ⟨f,fun x ↦ ⟨(hf _ x.val.property).differentiableAt (open_domain.mem_nhds x.val.property),rfl⟩⟩
  exact ⟨u,TopCat.PrelocalPredicate.sheafifyOf hu⟩

theorem unitOfFunction_apply (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f domain)
    (hn : ∀ z ∈ domain, f z ≠ 0) (x : domain) :
    (holomorphicMap (unitOfFunction f hf hn) x).val = f x.val := rfl

open Classical in
def scalarFunction (b : additive.group ⊤) (z : ℂ) : ℂ :=
  if h : z ∈ domain then b.val ⟨⟨z,h⟩,trivial⟩ else 0

theorem scalarFunction_holomorphic (b : additive.group ⊤) :
    DifferentiableOn ℂ (scalarFunction b) domain := by
  intro z hz
  let x : (⊤ : Opens base) := ⟨⟨z,hz⟩,trivial⟩
  obtain ⟨V,hx,i,g,hg⟩ := b.property x
  have hv : IsOpen (Subtype.val '' (V : Set domain)) :=
    open_domain.isOpenMap_subtypeVal _ V.isOpen
  have hd : DifferentiableAt ℂ g z := (hg ⟨x.val,hx⟩).1
  apply DifferentiableAt.differentiableWithinAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [hv.mem_nhds (show z ∈ Subtype.val '' (V : Set domain) from ⟨x.val,hx,rfl⟩)]
    with w hw
  obtain ⟨y,hy,rfl⟩ := hw
  rw [scalarFunction,dite_eq_left y.property]
  exact (hg ⟨y,hy⟩).2.symm

theorem exercise_II_2_function (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f domain)
    (hn : ∀ z ∈ domain, f z ≠ 0) :
    (∃ F : ℂ → ℂ, DifferentiableOn ℂ F domain ∧ ∀ z ∈ domain, Complex.exp (F z) = f z) ↔
      wind (holomorphicMap (unitOfFunction f hf hn)) = 0 := by
  rw [← holomorphic_log_iff]
  constructor
  · rintro ⟨F,hF,he⟩
    let g (z : ℂ) := F z / period
    have hp : scalar.pred (fun x : (⊤ : Opens base) ↦ g (point x)) :=
      ⟨g,fun x ↦ ⟨((hF _ x.val.property).differentiableAt
        (open_domain.mem_nhds x.val.property)).div_const _,rfl⟩⟩
    refine ⟨⟨_,TopCat.PrelocalPredicate.sheafifyOf hp⟩,Subtype.ext (funext fun x ↦ ?_)⟩
    apply Additive.toMul.injective
    apply Units.ext
    change Complex.exp (F (point x) / period * period) = f (point x)
    rw [div_mul_cancel₀ _ period_ne]
    exact he _ x.val.property
  · rintro ⟨b,hb⟩
    refine ⟨fun z ↦ scalarFunction b z * period,
      (scalarFunction_holomorphic b).mul_const period,fun z hz ↦ ?_⟩
    change Complex.exp (scalarFunction b z * period) = f z
    rw [scalarFunction,dite_eq_left hz]
    exact congrArg (fun w : HU ↦ unitValue (w.val ⟨⟨z,hz⟩,trivial⟩)) hb

end ANNS.ChapterII.AnnularExponential
