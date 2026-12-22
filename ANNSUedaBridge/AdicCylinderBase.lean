module

public import ANNSUedaBridge.AdicSplitCompletion
public import Oka.FiniteAlgebra
public import Oka.Slope

/-! # ANNS IV.2.20. Restriction to the zero section and extension from it via Oka's local homomorphisms -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open scoped Classical
namespace Cylinder
open Oka (HolGerm)
open Oka.HolGerm Oka.Preparation
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable (V)
abbrev Ring := HolGerm (V × ℂ)

def embedding (x : V) : V × ℂ := (x,0)
theorem emb_regular (x : V) : AnalyticAt ℂ (embedding V) x :=
  (ContinuousLinearMap.inl ℂ V ℂ).analyticAt _

def base : Ring V →+* HolGerm V :=
  Oka.Third.baseChange (embedding V) (a:=0) rfl (emb_regular V 0)

def lift : HolGerm V →+* Ring V :=
  Oka.Third.baseChange Prod.fst (a:=0) rfl ((ContinuousLinearMap.fst ℂ V ℂ).analyticAt _)

def w : Ring V := ofFun Prod.snd ((ContinuousLinearMap.snd ℂ V ℂ).analyticAt _)

variable {V}
theorem induced {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {π : V → B} (t : π 0 = 0) (h : AnalyticAt ℂ π 0)
    {f : B → ℂ} (q : AnalyticAt ℂ f 0) :
    Oka.Third.baseChange π t h (ofFun f q) = ofFun (f ∘ π) (q.comp_of_eq h t) := by
  rw [Oka.Third.baseChange, RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
    Oka.germAt_zero_center]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  have l := h.continuousAt.tendsto
  rw [t] at l
  exact l.eventually (Germ.coe_eq.mp (representative_germ (ofFun f q)))

theorem split (a : HolGerm V) : base V (lift V a) = a := by
  obtain ⟨f,h,e⟩ := a.property
  have u : ofFun f h = a := Subtype.ext e
  rw [← u,base,lift,induced,induced]
  rfl

theorem zero_base (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    base V (w V) = 0 := by
  rw [base,w,induced]
  rfl

end Cylinder
end
end ANNS.ChapterIV.JetTopology
