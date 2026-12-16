module

public import Oka.ConvexDiscrete

/-! Extension from all closed discrete subsets characterizes the Stein property. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

def Interpolates (A : Functions X) : Prop :=
  ∀ D : Set X, IsClosed D → _root_.IsDiscrete D → ∀ g : D → ℂ,
    ∃ s : A.Global, ∀ x : D, A.val s x = g x

theorem isolated (h : _root_.IsDiscrete K) (p : X) (hp : p ∈ K) :
    ∀ᶠ y in 𝓝 p, y ∈ K → y = p := by
  obtain ⟨V,hV,e⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp h p hp
  have i : p ∈ V := (show p ∈ V ∩ K by rw [e]; exact rfl).1
  filter_upwards [hV.mem_nhds i] with y hy hk
  exact (show y ∈ ({p} : Set X) by rw [← e]; exact ⟨hy,hk⟩)

theorem regular (a : Atlas A) (h : _root_.IsDiscrete K) (g : K → ℂ) :
    Stein.Regular A K g := by
  intro x
  obtain ⟨V,hv,ho,hx⟩ := mem_nhds_iff.mp (isolated h x.val x.property)
  let W : Opens X := ⟨V,ho⟩
  refine ⟨W,hx,ρ A.R le_top (a.scalars (g x)),fun y hy => ?_⟩
  rw [A.res,a.ev_scalars]
  exact congrArg g (Subtype.ext (hv y.property hy).symm)

theorem separates [T1Space X] (h : Interpolates A) : Separates A := by
  intro x y e
  let D := ({x,y} : Set X)
  have hf : D.Finite := (finite_singleton y).insert x
  obtain ⟨s,hs⟩ := h D hf.isClosed hf.isDiscrete (fun z => if z.val = x then 0 else 1)
  have d : A.val s x = 0 := by simpa using hs ⟨x,by simp [D]⟩
  have k : A.val s y = 1 := by simpa [Ne.symm e] using hs ⟨y,by simp [D]⟩
  exact ⟨s,by rw [d,k]; exact zero_ne_one⟩

theorem convex_of_interpolation [T1Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    (h : Interpolates A) : Convex A := by
  intro K hk
  by_contra hn
  obtain ⟨D,i,hd,d,g,hg⟩ := unbounded_on (A.hull_closed K) hn
  obtain ⟨s,hs⟩ := h D hd d g
  obtain ⟨r,hr⟩ := hk.exists_bound_of_continuousOn (A.continuous s).continuousOn
  obtain ⟨x,hx⟩ := hg r
  rw [← hs] at hx
  exact hx.not_ge (i x.property s r hr)

theorem interpolation_iff [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (a : Atlas A) : IsStein A ↔ Interpolates A := by
  refine ⟨fun h D hd d g => h.extend (a.analytic_discrete hd (isolated d))
    (regular a d g),fun h => (stein_iff a).mpr ?_⟩
  exact ⟨convex_of_interpolation h,separates h⟩
end Oka.Grauert.Convexity
