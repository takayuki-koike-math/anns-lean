module

public import ANNS.ChapterII.FrameGaugeFrame

/-! # ANNS II.3.65, II.3.73. The chart components of a globally closed zero-form are locally constant. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Gauge

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B]
    [DistribMulAction B (Fin 1 → ℂ)] [SMulCommClass B ℂ (Fin 1 → ℂ)]
    [ContinuousSMul B (Fin 1 → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))

open NativeIdentityCanonical NativeIdentityFlat Bundle
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1


abbrev chartDomain (i : J) : Opens M := ⟨c.U i,c.isOpen_U i⟩

def chart (i : J) (V : Opens M) (h : V ≤ chartDomain c i) : c.LocalFlatGauge V where
  gauge := c.transition i
  locally_constant j := (hc i j).comp_continuous
    (show Continuous (fun x : ↥((V : Set M) ∩ c.U j) ↦
      (⟨x.val,h x.property.1,x.property.2⟩ : ↥(c.U i ∩ c.U j))) from
      continuous_subtypeVal.subtype_mk _)
  transition j k x hx := c.cocycle i j k x (h hx)

variable (s : (forms c hc A).Closed ⊤)

def valAt (x : M) : Fin 1 → ℂ :=
  (show Open.Space A ⊤ 0 from s.val).val x (fun i ↦ i.elim0)

def coordinates (i : J) (x : M) : Fin 1 → ℂ :=
  c.transition i (c.cover x).choose x • valAt c hc A s x

omit [T2Space M] [SigmaCompactSpace M] in
theorem coordinates_eq (i j : J) (x : M) (hi : x ∈ c.U i) (hj : x ∈ c.U j) :
    c.transition i j x • coordinates c hc A s j x = coordinates c hc A s i x := by
  rw [coordinates,coordinates,← mul_smul,c.cocycle _ _ _ x hi hj (c.cover x).choose_spec]

theorem coordinates_constant (i : J) (V : Opens M) (h : V ≤ chartDomain c i)
    [ContractibleSpace V] :
    ∃ z : ℂ, ∀ x ∈ V, coordinates c hc A s i x = fun _ ↦ z := by
  let a : Open.Space A V 0 := Open.restriction A V ⊤ le_top s.val
  have ha : NativeOpenFlat.d c hc A V 0 a = 0 := by
    have e := ((forms c hc A).d 0).natural V ⊤ le_top s.val
    rw [s.property,map_zero] at e
    exact e
  let g := chart c hc i V h
  let b : Open.Space A₀ V 0 := g.scalarComponentsEquiv hc A A₀ 0 a 0
  have hb : NativeOpenFlat.d c₀ hc₀ A₀ V 0 b = 0 := by
    have e : g.scalarComponentsEquiv hc A A₀ 1 (NativeOpenFlat.d c hc A V 0 a) 0 =
        NativeOpenFlat.d c₀ hc₀ A₀ V 0 b := g.toScalarComponents_d hc A A₀ 0 a 0
    rw [← e,ha,map_zero]
    rfl
  obtain ⟨z,hz⟩ := (unitFrame (M := M) (E := E)).spans
    (line_rank c₀ hc₀ A₀) V ⟨b,hb⟩
  refine ⟨z,fun x hx ↦ ?_⟩
  let v : Fin 0 → TangentSpace 𝓘(ℝ,E) x := fun j ↦ j.elim0
  have he : b.val x v = z • (constantForm c₀ hc₀ A₀ ht₀ V 1).val x v :=
    congrArg (fun t : Open.Space A₀ V 0 ↦ t.val x v) hz.symm
  rw [constantForm_apply _ _ _ _ _ _ hx] at he
  funext k
  obtain rfl : k = 0 := Subsingleton.elim _ _
  have hp : b.val x v 0 = g.nativeEquiv hc x (a.val x v) 0 :=
    g.toScalarComponents_apply hc A A₀ a 0 x v
  unfold a at hp
  rw [Open.restriction_apply _ _ _ _ _ hx] at hp
  exact hp.symm.trans ((congrFun he 0).trans (mul_one z))

theorem coordinates_locallyConstant (i : J) :
    IsLocallyConstant (fun x : c.U i ↦ coordinates c hc A s i x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨V,hx,h,hV⟩ := shrink E (chartDomain c i) x.val x.property
  obtain ⟨z,hz⟩ := coordinates_constant c hc A s i V h
  filter_upwards [((V.isOpen.preimage continuous_subtypeVal).mem_nhds hx :
    (Subtype.val ⁻¹' (V : Set M)) ∈ nhds x)] with y hy
  exact (hz y.val hy).trans (hz x.val hx).symm

omit [T2Space M] [SigmaCompactSpace M] in
theorem coordinates_zero (i : J) (x : M) : coordinates c hc A s i x = 0 ↔ valAt c hc A s x = 0 :=
  smul_eq_zero_iff_eq (c.transition i (c.cover x).choose x)

end ANNS.ChapterII.LocalDeRham.Gauge
