module

public import Oka.SupportExcision
public import Oka.SupportDirect

/-! A sheaf supported at one point is determined by its global sections. Epimorphisms from such sheaves lift globally. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer Stein Cartan
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {U V W : Opens X} {p : X}


theorem Carries.sec_injective (h : Carries M U V) (i : V ≤ U) {s t : Sec M U}
    (he : rst M i s = rst M i t) : s = t := by
  obtain ⟨W,rfl,hw⟩ := h.split i
  apply eq_two (under M)
  · exact he
  · exact (hw le_rfl _).trans (hw le_rfl _).symm

theorem Carries.sec_onto (h : Carries M U V) (i : V ≤ U) (x : Sec M V) :
    ∃ y, rst M i y = x :=
  h.extend (injectiveResolution M) (q := 0) i x

def PointSupported (p : X) (M : SheafOfModules.{0} R) : Prop := moduleSupport M ⊆ {p}

namespace PointSupported

theorem carries (h : PointSupported p M) (hp : p ∈ V) : Carries M U V :=
  fun x _ hx => (show x = p from h hx).symm ▸ hp

theorem away (h : PointSupported p M) (hp : p ∉ V) : ZeroOn M V :=
  zeroOn_iff.mpr fun x hx hs => hp ((show x = p from h hs) ▸ hx)

theorem iso (h : PointSupported p M) (e : N ≅ M) : PointSupported p N :=
  (support_le (ZeroOn.iso e (zero_off M))).trans h

theorem sec_onto (h : PointSupported p M) (k : PointSupported p N) (a : M ⟶ N)
    (e : ∀ y : Sec N ⊤, lifts a y) : Function.Surjective (action a ⊤) := by
  intro y
  obtain ⟨V,i,hp,t,ht⟩ := e y p trivial
  obtain ⟨s,hs⟩ := (h.carries hp).sec_onto i t
  refine ⟨s,(k.carries hp).sec_injective i ?_⟩
  rw [← action_res,hs,ht]

theorem isZero (h : PointSupported p M) (k : Subsingleton (Sec M ⊤)) : IsZero M := by
  apply ZeroOn.global
  intro x
  refine ⟨⊤,trivial,?_⟩
  intro V i s
  by_cases hp : p ∈ V
  · obtain ⟨t,rfl⟩ := (h.carries hp).sec_onto i s
    rw [k.allEq t 0,rst_zero]
  exact h.away hp le_rfl s

end PointSupported

end Oka.Grauert
