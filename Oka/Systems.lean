module

public import Oka.Rows

/-! Local systems of tuples with finite generators. In particular, finite systems of relations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan.Sec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open AnalyticSheaf Transfer
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W T Y : Opens D}
variable {I J L : Type}
variable {M : Mod D}


/-- A linear family on the open Y. -/
structure Sys (M : Mod D) (I : Type) (Y : Opens D) where
  ok : ∀ {U : Opens D}, U ≤ Y → Vec M I U → Prop
  space : ∀ {U : Opens D} (i : U ≤ Y), ∃ S : Submodule (RingOn U) (Vec M I U),
    ∀ s, ok i s ↔ s ∈ S
  restrict : ∀ {U W : Opens D} {i : U ≤ Y} {s : Vec M I U}, ok i s →
    ∀ j : W ≤ U, ok (j.trans i) (rest M j s)
  join : ∀ {U W : Opens D} {i : U ⊔ W ≤ Y} {s : Vec M I (U ⊔ W)},
    ok (le_sup_left.trans i) (rest M le_sup_left s) →
    ok (le_sup_right.trans i) (rest M le_sup_right s) → ok i s

variable (P : Sys M I Y)

def Spans [Fintype J] (i : U ≤ Y) (g : J → Vec M I U) :=
  (∀ j, P.ok i (g j)) ∧
  ∀ {W : Opens D} (j : W ≤ U) (s : Vec M I W), P.ok (j.trans i) s →
    ∀ x ∈ W, ∃ T : Opens D, ∃ k : T ≤ W, x ∈ T ∧
      ∃ b : Row J T, combine (cutRows (k.trans j) g) b = rest M k s

def Generated (K : Set V) :=
  ∃ (U : Opens D) (i : U ≤ Y), K ⊆ region U ∧
    ∃ (J : Type) (_ : Fintype J) (g : J → Vec M I U), Spans P i g

def Sys.Finite := ∀ x ∈ Y, Generated P {x.val}

def all (M : Mod D) : Sys M Unit ⊤ where
  ok _ _ := True
  space _ := ⟨⊤,by simp⟩
  restrict _ _ := trivial
  join _ _ := trivial

omit [FiniteDimensional ℂ V]

theorem all_finite (h : M.IsFiniteType) : (all M).Finite := by
  intro x _
  obtain ⟨U,hx,J,fj,g,hg⟩ := SiteSections.getSections M h x
  refine ⟨U,le_top,singleton_subset_iff.mpr (mem_region.mpr hx),J,fj,fun j _ => g j,
    fun _ => trivial,?_⟩
  intro W i s _ p hp
  obtain ⟨T,k,l,ht,a,he⟩ := hg W i (s ()) p hp
  refine ⟨T,k,ht,a,?_⟩
  funext u
  cases u
  rw [combine_apply]
  exact he

variable [Fintype J]

theorem Sys.ok_combine {i : U ≤ Y} {g : J → Vec M I U} (hg : ∀ j, P.ok i (g j)) (a : Row J U) :
    P.ok i (combine g a) := by
  obtain ⟨S,hS⟩ := P.space i
  exact (hS _).mpr (S.sum_mem fun j _ => S.smul_mem _ ((hS _).mp (hg j)))

theorem Sys.ok_sub {i : U ≤ Y} {s t : Vec M I U} (hs : P.ok i s) (ht : P.ok i t) :
    P.ok i (s - t) := by
  obtain ⟨S,hS⟩ := P.space i
  exact (hS _).mpr (S.sub_mem ((hS _).mp hs) ((hS _).mp ht))

theorem Sys.ok_zero (i : U ≤ Y) : P.ok i 0 := by
  obtain ⟨S,hS⟩ := P.space i
  exact (hS _).mpr S.zero_mem

theorem vec_eq {s t : Vec M I (U ⊔ W)}
    (h : rest M le_sup_left s = rest M le_sup_left t)
    (k : rest M le_sup_right s = rest M le_sup_right t) : s = t := by
  funext i
  exact eq_two ((SheafOfModules.toSheaf _).obj M) _ _ (congrFun h i) (congrFun k i)

theorem vec_glue (s : Vec M I U) (t : Vec M I W)
    (h : rest M (inf_le_left (a := U) (b := W)) s = rest M inf_le_right t) :
    ∃ b : Vec M I (U ⊔ W), rest M le_sup_left b = s ∧ rest M le_sup_right b = t := by
  choose b hb hb' using fun i => glue_two ((SheafOfModules.toSheaf _).obj M)
    (s i) (t i) (congrFun h i)
  exact ⟨b,funext hb,funext hb'⟩

def relations (g : J → Vec M I U) : Sys (unit D) J U where
  ok i s := combine (cutRows i g) s = 0
  space i := ⟨LinearMap.ker (combine (cutRows i g)),fun _ => Iff.rfl⟩
  restrict := by
    intro W T i s h j
    have he := congrArg (rest M j) h
    rw [rest_combine,cut_cut,map_zero] at he
    exact he
  join := by
    intro W T i s h k
    apply vec_eq (U := W) (W := T)
    · rw [rest_combine,cut_cut,map_zero]
      exact h
    · rw [rest_combine,cut_cut,map_zero]
      exact k

theorem relations_finite [Fintype I] (h : Coherent (OX D) M) (g : J → Vec M I U) :
    (relations g).Finite := by
  intro p hp
  obtain ⟨W,i,hw,L,fl,G,hG,hs⟩ := solved_all M h (fun u j => g j u) p hp
  refine ⟨W,i,singleton_subset_iff.mpr (mem_region.mpr hw),L,fl,G,?_,?_⟩
  · intro l
    change combine (cutRows i g) (G l) = 0
    funext u
    rw [combine_apply]
    exact hG l u
  · intro T j a ha q hq
    have he : ∀ u, Transfer.Equation M (fun l => g l u) (j.trans i) a := by
      intro u
      change combine (cutRows _ g) _ = _ at ha
      exact (combine_apply _ _ u).symm.trans (congrFun ha u)
    obtain ⟨B,k,hb,b,he'⟩ := hs T j a he q hq
    refine ⟨B,k,hb,b,?_⟩
    funext u
    rw [combine_apply]
    exact he' u

end Oka.Cartan.Sec
