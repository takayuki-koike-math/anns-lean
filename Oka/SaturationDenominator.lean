module

public import Oka.SaturationFinite

/-! One global multiplier works with prescribed jets at finitely many points, and on closed discrete sets for a finite presentation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E F Z : Set Y} {p y : Y} {U V W : Opens Y}
variable (P Q : Submodule (Coeff S ⊤) (Sec M ⊤)) (K L : M.Submodule)
variable {T : Type} (v : T → Sec M ⊤) (s : Sec M ⊤)
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (H : IsStein B) (hM : Coherent S M)
variable (hs : Coherent S (SheafOfModules.unit S))

variable (d : Remmert.Isolated E) (n : E → ℕ)
include H hs b hM

include d in
theorem finite_clear (e : P.FG) (h : ∀ y : E, atPoint c M y.val s ∈ localSpan c P y.val) :
    ∃ r : Coeff S ⊤, r • s ∈ P ∧ ∀ y : E, global S y.val r - 1 ∈ maximal D y.val ^ n y := by
  obtain ⟨k,f,rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp e
  simp only [span_range] at h
  obtain ⟨r,hr,he⟩ := Nullstellensatz.multiplier_lift D b c d n H hs
    (Presentation.tuples_coherent hs) hM (Presentation.project f) s
    (fun y => local_expression c f s y.val (h y))
  exact ⟨r,(tuple_image f _).mp hr,he⟩

theorem clear (k : E.Finite) (h : ∀ y : E, atPoint c M y.val s ∈ localSpan c P y.val) :
    ∃ r : Coeff S ⊤, r • s ∈ P ∧ ∀ y : E, global S y.val r - 1 ∈ maximal D y.val ^ n y := by
  obtain ⟨Q,l,e,i⟩ := finite_reduction D c P b hM k.isCompact
  obtain ⟨r,hr,he⟩ := finite_clear D c Q s b H hM hs (finite_isolated k) n e
    (fun y => by rw [i _ y.property]; exact h y)
  exact ⟨r,l hr,he⟩

include D in
theorem denominator (p : Y) :
    atPoint c M p s ∈ localSpan c P p ↔
      ∃ r : Coeff S ⊤, Parameter.value D r p = 1 ∧ r • s ∈ P := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  constructor
  · intro h
    obtain ⟨r,hr,e⟩ := clear D c P s b H hM hs (E := {p}) (fun _ => 1)
      (finite_singleton _) (fun y => by rwa [show y.val = p from y.property])
    have k : global S p r - 1 ∈ maximal D p ^ 1 := e ⟨p,rfl⟩
    rw [pow_one,mem_maximal,map_sub,sub_eq_zero,map_one,eval_global] at k
    exact ⟨r,k,hr⟩
  rintro ⟨r,hr,k⟩
  have e := element c P k p
  rw [scalar] at e
  obtain ⟨u,hu⟩ := (StalkRing.unit_iff D b (global S p r)).mpr
    (by rw [eval_global,hr]; exact one_ne_zero)
  rw [← hu] at e
  simpa only [← mul_smul,Units.inv_mul,one_smul] using
    (localSpan c P p).smul_mem (↑(u⁻¹) : stalk S p) e
end Oka.Grauert.Saturation
