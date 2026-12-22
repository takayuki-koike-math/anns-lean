module

public import ANNS.ChapterIII.WeakRegularLimits

/-! # ANNS III.2.157. Every compact limit defines a section of the weak sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge.Singular

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}

open Oka.Grauert.Normalize
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {D : Set E} {b : E → X}
variable {Z : Set E} {u : X → E} {v : E → X} {g : E → E}

variable [LocallyCompactSpace X] {F : ℕ → C(U,ℂ)}

theorem hol_limit (s : ∀ n, Regular A (F n)) (l : Tendsto F atTop (𝓝 f))
    (h : x ∈ U) (y : x ∈ reg A) : Hol A x (extend f) := by
  obtain ⟨E,_,_,_,Z,u,v,m,_,g,k,j⟩ := y
  have e : g (u x) = u x := j.self_of_nhds.2 m.atPoint.mem
  have p : Tendsto g (𝓝 (u x)) (𝓝[Z] (u x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [e] using k.continuousAt.tendsto,
      j.mono fun _ r => r.1⟩
  have q := m.atPoint.back.comp p
  have t : ∀ᶠ z in 𝓝 (u x), v (g z) ∈ U ∧ ContinuousAt (v ∘ g) z ∧
      ∀ n, AnalyticAt ℂ (extend (F n) ∘ (v ∘ g)) z := by
    filter_upwards [q.eventually (U.isOpen.mem_nhds h),q.eventually m.near,
      p.eventually m.atPoint.right,k.eventually_analyticAt,j.eventually_nhds] with z a b c d r
    obtain ⟨i,o⟩ := germ_pull b c d (r.mono fun _ w => w.1)
    exact ⟨a,i,fun n => o _ (germ_regular (s n) a)⟩
  obtain ⟨D,i,d,o⟩ := mem_nhds_iff.mp t
  have a := through (b := v ∘ g) l d (fun _ hx => (i hx).2.1.continuousWithinAt)
    (fun _ hx => (i hx).1) (fun n _ hx => (i hx).2.2 n)
  refine (m.atPoint.represent _).mpr ⟨_,a _ o,?_⟩
  filter_upwards [m.inverse,m.atPoint.cont.eventually j,m] with w b c r
  simp only [Function.comp_apply,id_eq] at b ⊢
  rw [c.2 r.mem,b]

theorem weak_limit (s : ∀ n, Regular A (F n)) (l : Tendsto F atTop (𝓝 f))
    (x : X) (h : x ∈ U) : Weak A x (extend f) := by
  have p := U.isOpen.mem_nhds h
  have t := ((extend_continuous f).continuousAt p).norm
  refine ⟨‖extend f x‖+1,by positivity,?_⟩
  filter_upwards [p,t.eventually (gt_mem_nhds (lt_add_one _))] with y d z u
  exact ⟨hol_limit s l d u,le_of_lt z⟩

theorem weak_closure [SecondCountableTopology X] (h : f ∈ closure {w : C(U,ℂ) | Regular A w}) :
    ∀ x ∈ U, Weak A x (extend f) := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  obtain ⟨F,t,l⟩ := mem_closure_iff_seq_limit.mp h
  exact weak_limit t l

end ANNS.ChapterIII.Bumping.Runge.Singular
