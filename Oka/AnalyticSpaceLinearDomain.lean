module

public import Oka.AnalyticSpaceLinearPresentation
public import Oka.AnalyticSpaceLinearDescent

/-! Evaluation of sections on an entire test space lying over an open, and its naturality in the test space. -/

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

def Lands (f : T ⟶ Y) (V : Opens Y) : Prop := ∀ x, f.base x ∈ V

namespace Lands
variable (h : Lands f V)
include h

theorem mono (j : V ≤ U) : Lands f U := fun x => j (h x)
theorem comp (g : S ⟶ T) : Lands (g ≫ f) V := fun x => h (g.base x)
theorem full : (⊤ : Opens T) ≤ pre f.base V := fun x _ => h x

def onBase (h : Lands f V) : Coeff Y.R V →+* Coeff T.R ⊤ :=
  (ρ T.R h.full).comp (pull f.lift.σ V)

theorem onBase_germ (s : Coeff Y.R V) (x : T) :
    global T.R x (h.onBase s) = f.stalkMap x (germ Y.R (h x) s) :=
  (StalkRing.restrict T.R h.full trivial _).trans (pullAt_germ f.lift x (h x) s).symm

theorem onBase_natural (g : S ⟶ T) (s : Coeff Y.R V) :
    (h.comp g).onBase s = pull g.lift.σ ⊤ (h.onBase s) :=
  pull_res g.lift.σ h.full _

theorem onBase_res (j : V ≤ U) (s : Coeff Y.R U) :
    h.onBase (ρ Y.R j s) = (h.mono j).onBase s := by
  apply GermFamily.germ_ext
  intro x
  change global _ _ _ = global _ _ _
  rw [onBase_germ,onBase_germ,StalkRing.restrict]

omit h in
theorem onBase_eq {g : T ⟶ Y} (e : f = g) (u : Lands f V) (v : Lands g V) (s : Coeff Y.R V) :
    u.onBase s = v.onBase s := by subst g; rfl
end Lands

namespace Form
variable (a : Form M T) (h : Lands a.over U)

def read (a : Form M T) (h : Lands a.over U) : Sec M U →+ Coeff T.R ⊤ :=
  (ρ T.R h.full).toAddMonoidHom.comp (a.value U)

theorem read_germ (s : Sec M U) (x : T) : global T.R x (a.read h s) =
    germ T.R (show x ∈ pre a.over.base U from h x) (a.value U s) :=
  StalkRing.restrict T.R h.full trivial _

theorem read_scale (r : Coeff Y.R U) (s : Sec M U) :
    a.read h (r • s) = h.onBase r * a.read h s := by
  change ρ T.R h.full (component a.over.lift _ U (r • s)) = _
  rw [component_scale,map_mul]
  rfl

theorem read_natural (g : S ⟶ T) (s : Sec M U) :
    (a.reindex g).read (h.comp g) s = pull g.lift.σ ⊤ (a.read h s) :=
  pull_res g.lift.σ h.full _

theorem read_res (k : Lands a.over V) (j : V ≤ U) (s : Sec M U) :
    a.read k (rst M j s) = a.read (k.mono j) s := by
  apply GermFamily.germ_ext
  intro x
  refine (read_germ a _ _ x.val).trans ?_
  unfold value
  rw [component_cut,StalkRing.restrict]
  exact (read_germ a _ _ x.val).symm
end Form
end LinearSpace
end Oka.Grauert.AnalyticSpace
