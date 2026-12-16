module

public import Oka.CutGenerators

/-! A three-term resolution valid on every Stein subopen of a chosen neighbourhood. Its construction is local and allows the ranks to vary from chart to chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer SiteSections
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {M : SheafOfModules.{0} A.R}
variable {U V W L D : Opens X} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {g : I → Sec M U} {t : J → Row A.R I V} {i : V ≤ U}



open Presentation

abbrev rowSections (t : J → Row A.R I V) : J → Sec (tuples A.R I) V := t

omit [Fintype I] in
theorem lin_rows (t : J → Row A.R I V) (k : W ≤ V) (a : Row A.R J W) :
    lin (rowSections (A := A) t) k a = mix t k a := by
  change (∑ j, a j • cut k (t j)) = mix t k a
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mix,cut]

/-- An exact diagram on all smaller Stein opens. -/
structure Frame (A : Functions X) (M : SheafOfModules.{0} A.R) (D : Opens X) where
  I : Type
  J : Type
  K : Type
  fi : Fintype I
  fj : Fintype J
  fk : Fintype K
  U : Opens X
  V : Opens X
  W : Opens X
  i : V ≤ U
  k : W ≤ V
  l : D ≤ W
  g : I → Sec M U
  t : J → Row A.R I V
  b : K → Row A.R J W
  gen : Spans M g
  first : Relations g i t
  second : Relations (rowSections (A := A) t) k b

attribute [instance] Frame.fi Frame.fj Frame.fk

theorem frames_near (ha : Coherent A.R (SheafOfModules.unit A.R)) (h : Coherent A.R M)
    (p : X) : ∃ D : Opens X, p ∈ D ∧ Nonempty (Frame A M D) := by
  obtain ⟨U,hU,I,fi,g,hg⟩ := Thickening.generating h.1 p
  obtain ⟨V,i,hV,J,fj,t,ht⟩ := relations_near h g p hU
  obtain ⟨W,k,hW,K,fk,b,hb⟩ := relations_near (tuples_coherent ha)
    (rowSections (A := A) t) p hV
  exact ⟨W,hW,⟨⟨I,J,K,fi,fj,fk,U,V,W,i,k,le_rfl,g,t,b,
    fun i => hg.expand i,ht,hb⟩⟩⟩

namespace Frame
variable (F : Frame A M D)

def shrink (F : Frame A M D) (m : L ≤ D) : Frame A M L :=
  {F with l := m.trans F.l}

theorem j (m : L ≤ D) : L ≤ F.V := (m.trans F.l).trans F.k
theorem z (m : L ≤ D) : L ≤ F.U := (F.j m).trans F.i

def combine (g : I → Sec M U) (m : L ≤ U) : Row A.R I L →+ Sec M L where
  toFun := lin g m
  map_zero' := by simp [lin]
  map_add' := lin_add g m

def matrix (t : J → Row A.R I V) (m : L ≤ V) :
    Row A.R J L →+ Row A.R I L :=
  combine (A := A) (rowSections (A := A) t) m

omit [Fintype I] in
theorem matrix_def (t : J → Row A.R I V) (m : L ≤ V) (a : Row A.R J L) :
    matrix (A := A) t m a = mix t m a := lin_rows t m a

abbrev r (m : L ≤ D) := combine F.g (F.z m)
abbrev f (m : L ≤ D) := matrix (A := A) F.b (m.trans F.l)
abbrev q (m : L ≤ D) := matrix (A := A) F.t (F.j m)

theorem comp_zero (h : Relations g i t) (m : L ≤ V) (a : Row A.R J L) :
    combine g (m.trans i) (matrix (A := A) t m a) = 0 := by
  rw [matrix_def]
  change lin g _ _ = _
  rw [lin_mix t g i m]
  simp only [h.1]
  simp only [lin,rst_zero,smul_zero,Finset.sum_const_zero]

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem surj (h : Coherent A.R M) (H : SteinOpen A L) (m : L ≤ D) :
    Function.Surjective (F.r m) := span_solve H h F.gen _

theorem exact_one (h : Coherent A.R M) (H : SteinOpen A L) (m : L ≤ D)
    (a : Row A.R F.I L) (ha : F.r m a = 0) : ∃ b, F.q m b = a := by
  obtain ⟨b,hb⟩ := F.first.solve h H (F.j m) a ha
  exact ⟨b,(matrix_def _ _ _).trans hb⟩

theorem exact_two (h : Coherent A.R (SheafOfModules.unit A.R)) (H : SteinOpen A L) (m : L ≤ D)
    (a : Row A.R F.J L) (ha : F.q m a = 0) : ∃ b, F.f m b = a := by
  obtain ⟨b,hb⟩ := F.second.solve (tuples_coherent h) H (m.trans F.l) a ha
  exact ⟨b,(matrix_def _ _ _).trans hb⟩

end Frame

end Oka.Grauert.Cut
