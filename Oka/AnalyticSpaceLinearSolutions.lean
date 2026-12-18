module

public import Oka.AnalyticSpaceLinearLocal

/-! Global values on generators determine a linear form, and all solutions of a relation matrix occur. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan SplitExtension StalkModule Stein.Thickening LocalRank


namespace LinearSpace
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {M : SheafOfModules.{0} Y.R} {N : SheafOfModules.{0} X.R}
variable {U V : Opens Y}
variable {I J : Type} [Fintype I] [Fintype J]
variable {s : I → Sec M U} {j : V ≤ U} {r : J → Row Y.R I V}
variable {f : T ⟶ Y} {z : I → Coeff T.R ⊤}

theorem Form.read_eq {v w : Form M T} (e : v = w)
    (h : Lands v.over U) (l : Lands w.over U) (s : Sec M U) :
    v.read h s = w.read l s := by
  subst w
  rfl

theorem Form.read_ext {v w : Form M T} (b : v.over = w.over)
    (k : Generates M s) (h : Lands v.over U) (l : Lands w.over U)
    (e : ∀ i, v.read h (s i) = w.read l (s i)) : v = w := by
  obtain ⟨f,p⟩ := v
  obtain ⟨g,q⟩ := w
  change f = g at b
  subst g
  have d (i) : component f.lift p U (s i) = component f.lift q U (s i) := by
    apply GermFamily.germ_ext
    intro x
    exact (Form.read_germ ⟨f,p⟩ h _ x.val).symm.trans
      ((congrArg (global T.R x.val) (e i)).trans (Form.read_germ ⟨f,q⟩ l _ x.val))
  refine Form.ext rfl fun V a _ => Eq.trans ?_ (ρ_id _).symm
  change component f.lift p V a = component f.lift q V a
  apply GermFamily.germ_ext
  intro x
  have hx : f.base x.val ∈ V ⊓ U := ⟨x.property,h _⟩
  obtain ⟨D,r,t,m,u⟩ := k.expand inf_le_right (rst M inf_le_left a) (f.base x.val) hx
  let j := r.trans inf_le_left
  have t' : x.val ∈ pre f.base D := t
  rw [← StalkRing.restrict T.R (pre_le f.base j) t',
    ← StalkRing.restrict T.R (pre_le f.base j) t',
    ← component_cut f.lift p j,← component_cut f.lift q j]
  rw [rst_rst] at u
  simp only [← u,map_sum,component_scale,component_cut,d]

theorem form_of_solution (k : Generates M s) (t : Relators s j r)
    (h : Lands f V) (e : equations r h z = 0) :
    ∃! m : M ⟶ Target f, ∀ i, (Form.mk f m).read (h.mono j) (s i) = z i := by
  choose a d b using solution_on_stalk k t h e
  obtain ⟨m,w⟩ := realizes d k (h.mono j) b
  have v (i) : (Form.mk f m).read (h.mono j) (s i) = z i := by
    apply GermFamily.germ_ext
    intro x
    exact (Form.read_germ ⟨f,m⟩ _ _ x.val).trans
      ((w U (s i) ⟨x.val,j (h _)⟩).trans (b x.val i))
  exact ⟨m,v,fun n l => Form.injective f
    (Form.read_ext rfl k (h.mono j) (h.mono j) fun i => (l i).trans (v i).symm)⟩
end LinearSpace
end Oka.Grauert.AnalyticSpace
