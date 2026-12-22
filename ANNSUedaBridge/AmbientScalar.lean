module

public import ANNSUedaBridge.AmbientSheaves

/-! # ANNS IV.6.9. Recovering a single holomorphic representative on the full domain. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open Topology ANNS.ChapterIV.GermCohomology
open ANNS.ChapterIV.GermCohomology.Realization
namespace AnalyticGerm
variable {D W : Opens X} {U : Opens C}

def raw (s : (holomorphic X).group D) (x : X) : ℂ := by
  classical
  exact if h : x ∈ D then eval x (s.val ⟨x,h⟩) else 0

theorem raw_at (s : (holomorphic X).group D) {x : X} (hx : x ∈ D) :
    raw s x = eval x (s.val ⟨x,hx⟩) := dite_eq_left hx

theorem raw_near (s : (holomorphic X).group D) {x : X} (hx : x ∈ D) :
    ∃ (W : Set X) (ho : IsOpen W) (hw : x ∈ W) (f : X → ℂ)
      (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f W), raw s =ᶠ[𝓝 x] f ∧
        s.val ⟨x,hx⟩ = Main.scalarPointGerm W ho f hf x hw := by
  obtain ⟨T,ht,hp,f,hf,he⟩ := (show Regular id s.val from s.property) ⟨x,hx⟩
  refine ⟨T,ht,hp,f,hf,?_,he _ hp⟩
  filter_upwards [D.isOpen.mem_nhds hx,ht.mem_nhds (show x ∈ T from hp)] with y hy hy'
  exact (raw_at s hy).trans (congrArg (eval y) (he ⟨y,hy⟩ hy'))

theorem raw_hol (s : (holomorphic X).group D) :
    ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (raw s) D := by
  intro x hx
  obtain ⟨_,ho,hw,_,hf,he,_⟩ := raw_near s hx
  exact ((hf.contMDiffAt (ho.mem_nhds hw)).congr_of_eventuallyEq he).contMDiffWithinAt

theorem raw_germ (s : (holomorphic X).group D) {x : X} (hx : x ∈ D) :
    Main.scalarPointGerm D D.isOpen (raw s) (raw_hol s) x hx = s.val ⟨x,hx⟩ := by
  obtain ⟨_,_,_,_,_,he,eq⟩ := raw_near s hx
  exact (eq_raw he).trans eq.symm

def forgetUnit (u : (ambient X).group D) : (holomorphic X).group D :=
  ⟨fun p => (u.val p).toMul.val,u.property⟩

abbrev scalar (u : (ambient X).group D) := raw (forgetUnit u)

theorem scalar_hol (u : (ambient X).group D) :
    ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (scalar u) D := raw_hol _

theorem scalar_ne (u : (ambient X).group D) (x : X) (hx : x ∈ D) : scalar u x ≠ 0 := by
  rw [scalar,raw_at _ hx]
  exact eval_ne _ (u.val ⟨x,hx⟩)

theorem scalar_germ (u : (ambient X).group D) {x : X} (hx : x ∈ D) :
    Line.unitGerm D D.isOpen (scalar u) (scalar_hol u) (scalar_ne u) x hx =
      (u.val ⟨x,hx⟩).toMul :=
  Units.ext (raw_germ (forgetUnit u) hx)

end AnalyticGerm

end
end ANNS.ChapterIV.SmoothCurve
