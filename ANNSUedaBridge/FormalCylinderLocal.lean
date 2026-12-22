module

public import ANNSUedaBridge.FormalCylinderFamilies

/-! # ANNS IV.2.10. Normal variables and coefficient families over a moving center -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalCylinder

open Oka Oka.HolGerm Oka.Grauert.Coordinate
open FormalDisc FormalPrinciple.Change Tower
variable {d r n m l : ℕ}

variable {X : Type} [TopologicalSpace X] {B : X → E d} {x : X}

theorem near_read (hB : Continuous B) {a b : regular B x}
    (h : read B x x a = read B x x b) : ∀ᶠ z in 𝓝 x, read B x z a = read B x z b := by
  obtain ⟨f,hf⟩ := a.property
  obtain ⟨g,hg⟩ := b.property
  obtain ⟨u,e⟩ := hf.self_of_nhds
  obtain ⟨v,j⟩ := hg.self_of_nhds
  have p : ∀ᶠ y in 𝓝 (B x), f y = g y :=
    (Oka.germAt_eq_iff u v).mp (e.symm.trans (h.trans j))
  filter_upwards [hf,hg,hB.continuousAt.eventually p.eventually_nhds] with z h₁ h₂ h₃
  obtain ⟨u,e⟩ := h₁
  obtain ⟨v,j⟩ := h₂
  exact e.trans ((Oka.germAt_congr u v h₃).trans j.symm)

/-- Zero normal coordinates, with centers allowed to vary in the base. -/
abbrev along (B : X → E d) (r : ℕ) (z : X) := axis d r (B z)

theorem along_continuous (hB : Continuous B) (r : ℕ) :
    Continuous (along B r) := (axis d r).continuous.comp hB

theorem regular_include (a : regular B x) (r : ℕ) :
    (fun z => includeBase d r (a.val z)) ∈ regular (along B r) x := by
  obtain ⟨f,hf⟩ := a.property
  refine ⟨f ∘ base d r,?_⟩
  filter_upwards [hf] with z hz
  obtain ⟨u,e⟩ := hz
  have h : AnalyticAt ℂ f (base d r (along B r z)) := by simpa only [along,base_axis] using u
  refine ⟨h.comp ((base d r).analyticAt _),?_⟩
  refine (congrArg (includeBase d r) e).trans ?_
  exact (congrArg (includeBase d r)
    (show Oka.germAt f (B z) u = Oka.germAt f (base d r (along B r z)) h from by
      simp only [along,base_axis])).trans (substitute_fun _ h)

def lifted (B : X → E d) (x : X) (r : ℕ) : regular B x →+* regular (along B r) x where
  toFun a := ⟨_,regular_include a r⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (includeBase d r) _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul (includeBase d r) _ _)

def variableFamily (B : X → E d) (x : X) (i : Fin r) : regular (along B r) x :=
  ⟨fun _ => coord d r i, fun t => t (Fin.natAdd d i),
    Eventually.of_forall fun z => ⟨analytic_coord _ _, by
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun t => by
        change t (Fin.natAdd d i) = t (Fin.natAdd d i) + axis d r (B z) (Fin.natAdd d i)
        rw [axis_right,add_zero]⟩⟩

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
