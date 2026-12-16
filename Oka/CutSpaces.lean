module

public import Oka.CutGrowth

/-! Real Fréchet space operations used to lift Taylor expansions. Products and closed subspaces carry their induced metrics. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {E F G E' F' G' : Type}
variable [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
variable [AddCommGroup E'] [AddCommGroup F'] [AddCommGroup G']


structure Space (E : Type) [AddCommGroup E] where
  real : Module ℝ E
  metric : MetricSpace E
  iso : IsIsometricVAdd E E
  add : IsTopologicalAddGroup E
  scalar : ContinuousSMul ℝ E
  complete : CompleteSpace E
  separable : SeparableSpace E

namespace Space
variable (D : Space E) (T : Space F) (U : Space G)

def zero (x : ℕ → E) : Prop :=
  let _ := D.metric
  Tendsto x atTop (𝓝 0)

def rapid (x : Grid → E) : Prop :=
  let _ := D.real
  let _ := D.metric
  Growth x

def cont (f : E → F) : Prop :=
  let _ := D.metric
  let _ := T.metric
  Continuous f

def linear (f : E → F) : Prop :=
  let _ := D.real
  let _ := T.real
  ∀ (r : ℝ) x, f (r • x) = r • f x

def prod (D : Space E) (T : Space F) : Space (E × F) :=
  let _ := D.real
  let _ := D.metric
  let _ := D.iso
  let _ := D.add
  let _ := D.scalar
  let _ := D.complete
  let _ := D.separable
  let _ := T.real
  let _ := T.metric
  let _ := T.iso
  let _ := T.add
  let _ := T.scalar
  let _ := T.complete
  let _ := T.separable
  ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩

def pi (D : Space E) (I : Type) [Fintype I] : Space (I → E) :=
  let _ := D.real
  let _ := D.metric
  let _ := D.iso
  let _ := D.add
  let _ := D.scalar
  let _ := D.complete
  let _ := D.separable
  ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩

variable {D T U}

theorem rapid.prod {x : Grid → E} {y : Grid → F} (hx : D.rapid x) (hy : T.rapid y) :
    (D.prod T).rapid (fun p => (x p,y p)) := by
  let _ := D.real
  let _ := D.metric
  let _ := T.real
  let _ := T.metric
  intro r hr he
  exact (hx r hr he).prodMk_nhds (hy r hr he)

theorem rapid.pi {I : Type} [Fintype I] {x : Grid → I → E}
    (h : ∀ i, D.rapid (fun p => x p i)) : (D.pi I).rapid x := by
  let _ := D.real
  let _ := D.metric
  intro r hr he
  exact tendsto_pi_nhds.mpr (fun i => h i r hr he)

theorem rapid.sub {x y : Grid → E} (hx : D.rapid x) (hy : D.rapid y) :
    D.rapid (fun p => x p - y p) := by
  let _ := D.real
  let _ := D.metric
  let _ := D.add
  intro r hr he
  simp only [smul_sub]
  simpa only [sub_zero] using (hx r hr he).sub (hy r hr he)

theorem rapid.map {x : Grid → E} (hx : D.rapid x) {f : E →+ F}
    (hc : D.cont T f) (hl : D.linear T f) : T.rapid (fun p => f (x p)) := by
  let _ := D.real
  let _ := D.metric
  let _ := T.real
  let _ := T.metric
  intro r hr he
  simpa only [Function.comp_def,map_zero,show ∀ (r : ℝ) x, f (r • x) = r • f x from hl]
    using ((show Continuous f from hc).tendsto 0).comp (hx r hr he)

theorem preimage {f : E →+ F} {g : F →+ G}
    (hc : D.cont T f) (hl : D.linear T f) (hg : T.cont U g) (hl' : T.linear U g)
    (sq : ∀ x, g (f x) = 0) (onto : ∀ y, g y = 0 → ∃ x, f x = y)
    {y : Grid → F} (hy : T.rapid y) (he : ∀ p, g (y p) = 0) :
    ∃ x : Grid → E, D.rapid x ∧ ∀ p, f (x p) = y p := by
  let _ := D.metric
  let _ := D.real
  let _ := D.iso
  let _ := D.scalar
  let _ := D.separable
  let _ := D.complete
  let _ := T.metric
  let _ := T.real
  let _ := T.iso
  let _ := T.complete
  let _ := U.metric
  let _ := U.real
  let b : F →L[ℝ] G := ⟨{ __ := g, map_smul' := hl' },hg⟩
  let K := LinearMap.ker b.toLinearMap
  let a : E →ₗ[ℝ] F := { __ := f, map_smul' := hl }
  let A := a.codRestrict K (fun x => sq x)
  have hA : Continuous A := (show Continuous f from hc).subtype_mk _
  have ha : Function.Surjective A := by
    intro v
    obtain ⟨u,hu⟩ := onto v.val v.property
    exact ⟨u,Subtype.ext hu⟩
  let _ : IsIsometricVAdd K K := ⟨fun a x y => isometry_add_left a.val x.val y.val⟩
  let _ : CompleteSpace K := b.isClosed_ker.isComplete.completeSpace_coe
  let z : Grid → K := fun p => ⟨y p,he p⟩
  have hz : Growth z := fun r hr hk => tendsto_subtype_rng.mpr (hy r hr hk)
  obtain ⟨x,hx,h⟩ := lift A ha hA hz
  exact ⟨x,hx,fun p => congrArg Subtype.val (h p)⟩

end Space

end Oka.Grauert.Cut
