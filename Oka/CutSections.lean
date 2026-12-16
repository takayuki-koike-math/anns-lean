module

public import Oka.CutFamilyGraphs
public import Oka.CutTests
public import Oka.CechFaces
public import Oka.CutStart

/-! Pass from the topology of sections on open sets to the Fréchet structures of the unaugmented Čech towers. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Cech
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Map A B f} {sm : Montel.Smooth B}
variable {M : SheafOfModules.{0} A.R}
variable {U L : Opens X} {p : Y} {V W O : Opens Y}
variable {I : Type} {l : List I} {Ω Λ : I → Opens X} {n : ℕ}


/-- Multiplication on sections over an open above V uses pullback on the base. -/
abbrev scalarsOver (g : Map A B f) (M : SheafOfModules.{0} A.R) (i : U ≤ pre f V) :
    Module (Coeff B.R V) (Sec M U) :=
  Module.compHom _ ((ρ A.R i).comp (pull g.ringMap V))

structure Sections (sm : Montel.Smooth B) (g : Map A B f) (M : SheafOfModules.{0} A.R) where
  S : ∀ U, Space (Sec M U)
  res : ∀ {U L : Opens X} (k : L ≤ U), (S U).cont (S L) (rest M k)
  over : ∀ {U : Opens X} {V : Opens Y} (i : U ≤ pre f V),
    let _ := scalarsOver g M i
    ∃ P : Profile sm V (Sec M U), P.S = S U

def OpenCut (A : Functions X) (s : Coeff A.R U) (_k : L ≤ U) :=
  ∀ x : U, x.val ∈ L ↔ ‖A.ev x s‖ < 1

/-- A restriction to a relatively compact open has compact image of some
neighbourhood of zero. Both opens may be required to be Stein. -/
def CompactSections (S : Sections sm g M) : Prop :=
  ∀ {U L : Opens X} (k : L ≤ U), SteinOpen A U → SteinOpen A L →
    IsCompact (closure (L : Set X)) → closure (L : Set X) ⊆ U →
    CompactMap (S.S U) (S.S L) (rest M k)

def Division (S : Sections sm g M) : Prop :=
  ∀ {U L : Opens X} (k : L ≤ U), SteinOpen A U →
    ∀ s : Coeff A.R U, OpenCut A s k →
      Graph (S.S U) (S.S L) (termAxis M s k)

namespace Sections
variable (S : Sections sm g M)

abbrev coSpace (Ω : I → Opens X) (l : List I) (n : ℕ) (V : Opens Y) :
    Space (Co M Ω (pre f V) l n) :=
  let _ := Fintype.ofFinite (Pick l n)
  Space.family (fun t => S.S (area Ω (pre f V) t))

def overOpen (S : Sections sm g M) (i : U ≤ pre f V) :
    let _ := scalarsOver g M i
    Profile sm V (Sec M U) :=
  let _ := scalarsOver g M i
  (S.over i).choose

def coProfile (S : Sections sm g M) (Ω : I → Opens X) (l : List I) (n : ℕ) (V : Opens Y) :
    Profile sm V (Sec (Cech.sheaf g.ringMap M Ω l n) V) := by
  let _ := Fintype.ofFinite (Pick l n)
  let _ : ∀ t : Pick l n, Module (Coeff B.R V) (Sec M (area Ω (pre f V) t)) :=
    fun t => scalarsOver g M (area_le t)
  exact Profile.family (fun t => S.overOpen (area_le (Ω := Ω) (U := pre f V) t))

theorem coProfile_S (Ω : I → Opens X) (l : List I) (n : ℕ) (V : Opens Y) :
    (S.coProfile Ω l n V).S = S.coSpace Ω l n V := by
  let _ := Fintype.ofFinite (Pick l n)
  apply congrArg (Space.family (E := fun t : Pick l n => Sec M (area Ω (pre f V) t)))
  exact funext fun t => (S.over (area_le t)).choose_spec

theorem co_res (h : Λ ≤ Ω) (k : W ≤ V) :
    (S.coSpace Ω l n V).cont (S.coSpace Λ l n W) (Cech.res h (pre_le f k)) := by
  let _ := Fintype.ofFinite (Pick l n)
  exact family_cont (D := fun t => S.S (area Ω (pre f V) t))
    (T := fun t => S.S (area Λ (pre f W) t))
    (f := fun t => rest M (Cech.mono h (pre_le f k) t))
    (fun _ => S.res _)

theorem co_diff (Ω : I → Opens X) (l : List I) (n : ℕ) (V : Opens Y) :
    (S.coSpace Ω l n V).cont (S.coSpace Ω l (n+1) V) δ := by
  let _ : ∀ U, MetricSpace (Sec M U) := fun U => (S.S U).metric
  let _ : ∀ U, IsTopologicalAddGroup (Sec M U) := fun U => (S.S U).add
  have hd (t : Pick l (n+1)) : Continuous (fun x : Co M Ω (pre f V) l n => δ x t) := by
    obtain ⟨T⟩ := Blocks.Faces.exists_faces M t
    simp_rw [T.formula]
    apply continuous_finsetSum
    intro a _
    have h : Continuous (rest M (T.le Ω (pre f V) a)) := S.res _
    have e : Continuous (fun x : Co M Ω (pre f V) l n => x (T.face a)) :=
      continuous_apply (T.face a)
    exact (h.comp e).const_smul (T.sign a)
  exact continuous_pi hd

def fields (S : Sections sm g M) (Ω : I → Opens X) (l : List I) :
    Fields sm (start (Cech.tower g.ringMap M Ω l)) where
  atOpen n V := S.coProfile Ω l (index n) V
  diff n V := by
    rw [coProfile_S,coProfile_S]
    cases n with
    | zero =>
      let _ := (S.coSpace Ω l 1 V).metric
      exact (show Continuous (fun _ : Co M Ω (pre f V) l 1 => (0 : Co M Ω (pre f V) l 1)) from continuous_const)
    | succ n =>
      change Space.cont _ _ (action (if n+1 = 0 then 0 else Cech.differential g.ringMap M Ω l (n+1)) V)
      rw [ite_eq_right (Nat.succ_ne_zero _)]
      exact S.co_diff Ω l (n+1) V
  res n V W k := by
    rw [coProfile_S,coProfile_S]
    exact S.co_res le_rfl k

theorem relative (h : Λ ≤ Ω) :
    Relative (S.fields Ω l) (S.fields Λ l) (first (Cech.shrinkCover g.ringMap h M l)) := by
  intro n V
  change (S.coProfile Ω l (index n) V).S.cont (S.coProfile Λ l (index n) V).S
    (action (if index n = 0 then 0 else Cech.narrow g.ringMap h M l (index n)) V)
  have ne : index n ≠ 0 := by cases n <;> simp [index]
  rw [ite_eq_right ne,coProfile_S,coProfile_S]
  exact S.co_res h le_rfl

end Sections

end Oka.Grauert.Cut
