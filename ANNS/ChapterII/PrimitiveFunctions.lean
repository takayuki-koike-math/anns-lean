module

public import ANNS.ChapterII.PrimitiveSheaf

/-! # ANNS II.3.84. Representatives for the actual sheaf comparison -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ChapterII.Primitive

open OrderedCech.TopologicalComparison

open OrderedCech.Comparison
open NativeCechForms NativeCechFlat NativeIdentityCanonical NativeIdentityFlat

variable (E : Type*) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {κ : Type} (U : κ → Opens M) (hU : Good U)

def value (f : Functions E U) (j : κ) (x : M) : ℂ :=
  (f (fun _ ↦ j)).val x (fun i : Fin 0 ↦ i.elim0) 0

theorem native_value (z : cycles U ℂ 1) (t : Fin 2 → κ) (x : OrderedCech.meet U t) :
    ((nativeCycle E U hU z).val.val t).val x.val (fun i : Fin 0 ↦ i.elim0) 0 =
      (toSections U ℂ 1 z.val t).val x := by
  change (constantCochain (cocycle M 1) (flat M 1) (atlas M 1 E)
    (transitions M 1) U 1 (rankOne U 1 z.val) t).val x.val _ 0 = _
  have h := constantCochain_apply (cocycle M 1) (flat M 1) (atlas M 1 E)
    (transitions M 1) U 1 (rankOne U 1 z.val) (tupleAt t x)
  have e := constantForm_apply (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1)
    (intersection U t) (rankOne U 1 z.val (tupleAt t x)) (show x.val ∈ intersection U t from x.property)
    (fun k : Fin 0 ↦ k.elim0)
  exact (congrArg (fun w ↦ w.val x.val (fun k : Fin 0 ↦ k.elim0) 0) h).trans (congrFun e 0)

def Represents (a : ScalarForm E U) (z : A (GX M ℂ) U 1) (f : Functions E U) : Prop :=
  deriv E U f = augmentation (atlas M 1 E) U 1 a.val ∧
  ∀ (t : Fin 2 → κ) (x : OrderedCech.meet U t),
    (z t).val x = value E U f (t 0) x.val - value E U f (t 1) x.val

theorem represents_of_delta (a : ScalarForm E U) (w : cycles U ℂ 1) (f : Functions E U)
    (hf : deriv E U f = augmentation (atlas M 1 E) U 1 a.val)
    (hw : (nativeCycle E U hU w).val.val = -coboundary (atlas M 1 E) U 0 0 f) :
    Represents E U a (toSections U ℂ 1 w.val) f := by
  refine ⟨hf,?_⟩
  intro t x
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] := ⟨t 0,t 1,by funext k; fin_cases k <;> rfl⟩
  have h := pair (cocycle M 1) (flat M 1) (atlas M 1 E) U (nativeCycle E U hU w)
    f hw i j (x.property 0) (x.property 1)
  exact (native_value E U hU w ![i,j] x).symm.trans
    (congrArg (fun u ↦ u (fun k : Fin 0 ↦ k.elim0) 0) h)

theorem example_3_84_representatives (a : ScalarForm E U)
    (z : A (GX M ℂ) U 1) (hz : d (GX M ℂ) U 1 z = 0)
    (he : example_3_84 E U hU (ScalarClass E U a) = cl z hz) :
    ∃ f : Functions E U, Represents E U a z f := by
  obtain ⟨b,rfl⟩ := toSections_surjective hU.connected ℂ 1 z
  have hb : CechCochains.coboundary (sets U) ℂ 1 b = 0 :=
    toSections_injective U ℂ 2 ((toSections_d b).trans (hz.trans (map_zero _).symm))
  let w : cycles U ℂ 1 := ⟨b,hb⟩
  obtain ⟨f,hf,hw⟩ := (scalar_iff E U hU a w).mp he
  exact ⟨f,represents_of_delta E U hU a w f hf hw⟩

theorem example_3_84_forward (a : ScalarForm E U) :
    ∃ (z : A (GX M ℂ) U 1) (hz : d (GX M ℂ) U 1 z = 0) (f : Functions E U),
      Represents E U a z f ∧ example_3_84 E U hU (ScalarClass E U a) = cl z hz := by
  obtain ⟨z,hz,he⟩ := cl_surj (example_3_84 E U hU (ScalarClass E U a))
  obtain ⟨f,hf⟩ := example_3_84_representatives E U hU a z hz he.symm
  exact ⟨z,hz,f,hf,he.symm⟩

theorem example_3_84_reverse (z : A (GX M ℂ) U 1) (hz : d (GX M ℂ) U 1 z = 0) :
    ∃ (a : ScalarForm E U) (f : Functions E U),
      Represents E U a z f ∧ example_3_84 E U hU (ScalarClass E U a) = cl z hz := by
  obtain ⟨b,rfl⟩ := toSections_surjective hU.connected ℂ 1 z
  have hb : CechCochains.coboundary (sets U) ℂ 1 b = 0 :=
    toSections_injective U ℂ 2 ((toSections_d b).trans (hz.trans (map_zero _).symm))
  let w : cycles U ℂ 1 := ⟨b,hb⟩
  let v := nativeCycle E U hU w
  let a := glued (cocycle M 1) (flat M 1) (atlas M 1 E) U v
  let f := weighted (cocycle M 1) (flat M 1) (atlas M 1 E) U v
  have hw := weighted_delta (cocycle M 1) (flat M 1) (atlas M 1 E) U v
  have hf := weighted_d (cocycle M 1) (flat M 1) (atlas M 1 E) U v
  exact ⟨a,f,represents_of_delta E U hU a w f hf hw,(scalar_iff E U hU a w).mpr ⟨f,hf,hw⟩⟩

end ANNS.ChapterII.Primitive
