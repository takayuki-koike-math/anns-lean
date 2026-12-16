module

public import ANNS.ChapterII.AnnulusBoundarySequence

/-! # Exercise II.2. Positive evaluation of the integral degree-one sheaf class

The continuous exponential has acyclic middle term by II.3.86. Exactness,
the radial lifting criterion and the positive coordinate loop construct the
isomorphism to ℤ. The negative sign is checked directly on Čech jumps below.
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

def sectionMap (f : CU) : C(domain,ℂˣ) where
  toFun x := (f.val ⟨x,trivial⟩).toMul
  continuous_toFun := (show Continuous f.val from f.property).comp
    (show Continuous (fun x : domain ↦ (⟨x,trivial⟩ : (⊤ : Opens base))) from
      continuous_id.subtype_mk _)

abbrev holomorphicMap (f : HU) := sectionMap (forgetUnits.hom.app (op ⊤) f)

def negativeWind : CU →+ ℤ :=
  AddMonoidHom.mk' (fun f ↦ -wind (sectionMap f)) (by
    intro f g
    change -wind (sectionMap f * sectionMap g) = _
    rw [wind_mul,neg_add])

theorem deltaC_surjective : Function.Surjective deltaC := by
  intro z
  obtain ⟨a,ha⟩ := Sheaf.H.longSequence_exact₁ (ExponentialSequence.sequence_exact base)
    z (ExponentialSequence.scalar_acyclic (X := base) (n := 0) _) rfl
  let e := Sheaf.H.equiv₀ (ExponentialSequence.units base) (isTerminalTop (α := Opens base))
  refine ⟨e a,?_⟩
  exact (congrArg (connectingS (ExponentialSequence.sequence_exact base) 0)
    (e.symm_apply_apply a)).trans ha

theorem deltaC_zero (f : CU) : deltaC f = 0 ↔ negativeWind f = 0 := by
  change deltaC f = 0 ↔ -wind (sectionMap f) = 0
  rw [neg_eq_zero]
  constructor
  · intro h
    obtain ⟨b,hb⟩ := Sheaf.H.longSequence_equiv₀_exact₃ (ExponentialSequence.sequence_exact base)
      (isTerminalTop (α := Opens base)) f h
    let g : C(domain,ℂ) := ⟨fun x ↦ b.val ⟨x,trivial⟩,
      (show Continuous b.val from b.property).comp (continuous_id.subtype_mk _)⟩
    exact wind_exp _ g (fun x ↦ congrArg (fun v : CU ↦ (v.val ⟨x,trivial⟩).toMul) hb)
  · intro h
    obtain ⟨g,hg⟩ := log_of_wind_zero _ h
    let b : S (ExponentialSequence.scalars base).obj ⊤ :=
      ⟨fun x ↦ g x.val,g.continuous.comp continuous_subtypeVal⟩
    have he : (ExponentialSequence.exponential base).hom.app (op ⊤) b = f :=
      Subtype.ext (funext fun x ↦ congrArg Additive.ofMul (hg x.val))
    rw [← he]
    change connectingS (ExponentialSequence.sequence_exact base) 0
      ((Sheaf.H.equiv₀ (ExponentialSequence.units base) (isTerminalTop (α := Opens base))).symm _) = 0
    rw [← Sheaf.H.equiv₀_symm_naturality]
    exact connectingS_zero (ExponentialSequence.sequence_exact base) _

theorem deltaC_eq (f g : CU) : deltaC f = deltaC g ↔ negativeWind f = negativeWind g := by
  rw [← sub_eq_zero,← map_sub,deltaC_zero,map_sub,sub_eq_zero]

def evaluate : ZH →+ ℤ :=
  AddMonoidHom.mk' (fun x ↦ negativeWind (deltaC_surjective x).choose) (by
    intro x y
    rw [← map_add]
    exact (deltaC_eq _ _).mp (by rw [map_add,(deltaC_surjective _).choose_spec,
      (deltaC_surjective _).choose_spec,(deltaC_surjective _).choose_spec]))

theorem evaluate_deltaC (f : CU) : evaluate (deltaC f) = negativeWind f :=
  (deltaC_eq _ _).mp (deltaC_surjective _).choose_spec

theorem evaluate_delta (f : HU) : evaluate (delta f) = -wind (holomorphicMap f) := by
  rw [← delta_forget]
  exact evaluate_deltaC _

theorem evaluate_coordinate : evaluate (delta coordinate) = -1 := by
  rw [evaluate_delta]
  exact congrArg Neg.neg wind_coordinate

def positive : ZH ≃+ ℤ := AddEquiv.ofBijective evaluate (by
  constructor
  · intro x y
    obtain ⟨f,rfl⟩ := deltaC_surjective x
    obtain ⟨g,rfl⟩ := deltaC_surjective y
    rw [evaluate_deltaC,evaluate_deltaC]
    exact (deltaC_eq f g).mpr
  · intro n
    refine ⟨(-n) • delta coordinate,?_⟩
    rw [map_zsmul,evaluate_coordinate,zsmul_eq_mul,Int.cast_id,neg_mul_neg,mul_one])

theorem exercise_II_2_i (f : HU) :
    positive (delta f) = -winding (loopClass
      (basedPhase (around (holomorphicMap f)) (around_closed (holomorphicMap f)))) :=
  evaluate_delta f

theorem exercise_II_2_ii_boundary : positive (delta coordinate) = -1 := evaluate_coordinate

end ANNS.ChapterII.AnnularExponential
