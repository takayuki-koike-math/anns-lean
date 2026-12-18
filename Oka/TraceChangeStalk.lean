module

public import Oka.TraceChangeTransport

/-! A quotient presentation on the derived direct image is equivalent to the corresponding reduction on fibre cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}
variable [T2Space X] (hf : ProperSupport f M) (hn : ProperSupport f N)

include hf hn

theorem map_onto (v : M ⟶ N) :
    let _ := TraceGerm.moduleAt u.σ p M q
    let _ := TraceGerm.moduleAt u.σ p N q
    Function.Surjective (TraceGerm.map u.σ p q v) ↔
      Function.Surjective (morph c p (higher u q v)) :=
  surjective u.σ p q v hf hn c

theorem zero_iff (x : source u.σ c p M q) (v : M ⟶ N) :
    let _ := TraceGerm.moduleAt u.σ p M q
    let _ := TraceGerm.moduleAt u.σ p N q
    TraceGerm.map u.σ p q v (SupportTrace.equiv u.σ c p M hf q x) = 0 ↔
      morph c p (higher u q v) x = 0 := by
  let e := SupportTrace.equiv u.σ c p N hn q
  have t := SupportTrace.natural u.σ c p hf hn v q x
  exact ⟨fun a => e.injective (t.trans (a.trans (map_zero e).symm)),fun a =>
    t.symm.trans ((congrArg e a).trans (map_zero e))⟩

theorem at_iff (P : Ideals S) (v : M ⟶ N) :
    Reduces u.σ p q (P p) v ↔ At c P (higher u q v) p := by
  let _ := TraceGerm.moduleAt u.σ p M q
  let _ := TraceGerm.moduleAt u.σ p N q
  let e := SupportTrace.equiv u.σ c p M hf q
  have z := zero_iff u q c p hf hn
  have m := mem u.σ p q hf c P
  constructor
  · intro h
    refine ⟨(map_onto u q c p hf hn v).mp h.1,fun x => ?_⟩
    exact (z x v).symm.trans ((LinearMap.mem_ker.symm.trans
      (Iff.of_eq (congrArg (fun U => e x ∈ U) h.2))).trans (m x))
  intro h
  refine ⟨(map_onto u q c p hf hn v).mpr h.1,?_⟩
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  exact LinearMap.mem_ker.trans ((z x v).trans ((h.2 x).trans (m x).symm))
end Oka.Grauert.TraceChange
