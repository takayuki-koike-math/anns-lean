module

public import Oka.CutTraceCompact

/-! Joint action after pullback from the base, and continuity of free presentations on reduced spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U V W L D : Opens X} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Charts.System
variable [Context A] (T : System A M)


abbrev S (U : Opens X) := (T.H U).space

section
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] {B : Functions Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (sm : Smooth B) (g : Map A B f)

include sm in
theorem cont_lift {O : Opens Y} (i : U ≤ pre f O) :
    (hol sm O).cont (scalars A U) (liftScalar g i) := by
  let b := (ρ A.R i).comp (pull g.ringMap O)
  apply test_cont (hol sm O) b.toAddMonoidHom
  intro _ p
  change Continuous fun a => A.ev p (liftScalar g i a)
  simp only [ev_lift]
  exact hol_cont_ev sm _

def induced (T : System A M) (sm : Smooth B) (g : Map A B f) : Sections sm g M where
  S := T.S
  res := T.res
  over := by
    intro U O i
    let _ := scalarsOver g M i
    let _ := (T.H U).t
    let _ := T.act U
    have e (r : ℝ) (x : Sec M U) : r • x = Compact.scalar sm O r • x := by
      change ground A U r • x = liftScalar g i (Compact.scalar sm O r) • x
      congr 1
      exact A.ext fun p => by rw [ev_lift,Compact.ev_scalar,ground,Context.value]
    obtain ⟨P,hP⟩ := Frechet_probes U (T.H U)
    refine ⟨⟨T.S U,e,⟨fun a => ?_⟩,P,?_,?_⟩,rfl⟩
    · exact continuous_const_smul (liftScalar g i a)
    · intro j r x hr
      rw [← e]
      exact hP _ _ _ hr
    · intro a x z ha hx
      let _ := (hol sm O).metric
      have hc : Continuous (liftScalar g i) := cont_lift sm g i
      have hz : liftScalar g i 0 = 0 := by simp [liftScalar]
      have hl := (hc.tendsto _).comp ((hol_zero sm _).mpr ha)
      rw [hz] at hl
      change Tendsto (fun n => liftScalar g i (a n) • x n) atTop (𝓝 0)
      simpa only [Function.comp_def,zero_smul] using hl.smul hx

end

open Oka.Grauert.Cut.Frame

theorem cont_row (g : I → Sec M U) (m : L ≤ U) :
    ((scalars A L).pi I).cont (T.S L) (Frame.combine g m) := by
  let _ := (T.H L).t
  let _ := (T.H L).add
  let _ := T.act L
  change Continuous (fun a : Row A.R I L => ∑ j, a j • rst M m (g j))
  exact continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const

theorem lin_row (g : I → Sec M U) (m : L ≤ U) :
    ((scalars A L).pi I).linear (T.S L) (Frame.combine g m) := by
  intro r a
  change lin g m (r • a) = ground A L r • lin g m a
  rw [row_smul,lin_smul]

theorem cont_mat (t : J → Row A.R I V) (m : L ≤ V) :
    ((scalars A L).pi J).cont ((scalars A L).pi I) (matrix (A := A) t m) := by
  change Continuous (fun a : Row A.R J L => matrix (A := A) t m a)
  apply continuous_pi
  intro i
  simp only [matrix_def,mix]
  exact continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const

theorem lin_mat (t : J → Row A.R I V) (m : L ≤ V) :
    ((scalars A L).pi J).linear ((scalars A L).pi I) (matrix (A := A) t m) := by
  intro r a
  change matrix (A := A) t m (r • a) = r • matrix (A := A) t m a
  rw [row_smul,row_smul]
  exact lin_smul (rowSections (A := A) t) m a _

end Charts.System

end Oka.Grauert.Cut
