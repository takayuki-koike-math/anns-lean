module

public import Oka.CutApproximation
public import Oka.GrauertRelative

/-! Finite intersections of strict unit sublevels form a system of Stein test opens when the ambient functions give local inequalities. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y] {A : Functions Y}
variable {U V W O : Opens Y} {p : Y} {s : A.Global}


def level (A : Functions Y) (s : A.Global) : Opens Y :=
  ⟨{x | ‖A.val s x‖ < 1},isOpen_lt (A.continuous s).norm continuous_const⟩

theorem stein_level (h : SteinOpen A U) (s : A.Global) : SteinOpen A (U ⊓ level A s) := by
  let W := U ⊓ level A s
  let i : W ≤ U := inf_le_left
  let l : W → U := Set.inclusion i
  have cl : Continuous l := (chart_of_le A i).emb.continuous
  apply (chart_of_le A i).stein h
  intro K hK
  have e : ∃ r : ℝ, r < 1 ∧ ∀ x ∈ K, ‖A.val s x.val‖ ≤ r := by
    by_cases hn : K.Nonempty
    · obtain ⟨x,_,hx⟩ := hK.exists_isMaxOn hn
        ((A.continuous s).norm.comp continuous_subtypeVal).continuousOn
      exact ⟨_,show ‖A.val s x.val‖ < 1 from x.property.2,fun _ h => hx h⟩
    exact ⟨0,zero_lt_one,fun x hx => (hn ⟨x,hx⟩).elim⟩
  obtain ⟨r,hr,he⟩ := e
  let L := (onOpen A U).hull (l '' K)
  have hL : IsCompact (Subtype.val '' L) :=
    (IsStein.convex h _ (hK.image cl)).image continuous_subtypeVal
  let C := (Subtype.val '' L) ∩ {x | ‖A.val s x‖ ≤ r}
  have hc : IsCompact C := hL.inter_right (isClosed_le (A.continuous s).norm continuous_const)
  have sub : C ⊆ (W : Set Y) := by
    rintro x ⟨⟨y,_,rfl⟩,hz⟩
    exact ⟨y.property,lt_of_le_of_lt hz hr⟩
  have hw : IsCompact ((Subtype.val : W → Y) ⁻¹' C) := by
    apply W.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff.mpr
    have eq : (Subtype.val : W → Y) '' (Subtype.val ⁻¹' C) = C :=
      Set.image_preimage_eq_of_subset (by rwa [Subtype.range_val])
    exact (congrArg IsCompact eq).mpr hc
  apply hw.of_isClosed_subset ((onOpen A W).hull_closed K)
  intro x hx
  have hl : l x ∈ L := hull_maps (A := onOpen A W) (B := onOpen A U) (j := l)
    (chart_of_le A i).globals hx
  let t : (onOpen A W).Global := ρ A.R (show Open.up W ⊤ ≤ ⊤ from le_top) s
  have eq (y : W) : (onOpen A W).val t y = A.val s y.val :=
    A.res _ ⟨y.val,Open.up_top W y.property⟩ s
  refine ⟨⟨l x,hl,rfl⟩,?_⟩
  change ‖A.val s x.val‖ ≤ r
  rw [← eq]
  exact hx t r (fun y hy => by rw [eq]; exact he _ hy)

def region (A : Functions Y) (U : Opens Y) : List A.Global → Opens Y
  | [] => U
  | s :: l => region A U l ⊓ level A s

theorem region_iff (l : List A.Global) (x : Y) :
    x ∈ region A U l ↔ x ∈ U ∧ ∀ s ∈ l, ‖A.val s x‖ < 1 := by
  induction l with
  | nil => simp [region]
  | cons t l h =>
    change x ∈ region A U l ∧ ‖A.val t x‖ < 1 ↔ _
    rw [h,List.forall_mem_cons]
    tauto

theorem region_le (A : Functions Y) (U : Opens Y) (l : List A.Global) : region A U l ≤ U :=
  fun x hx => ((region_iff _ x).mp hx).1

theorem region_eq (l : List A.Global) (k : region A U l ≤ V) (j : V ≤ U) :
    region A V l = region A U l := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,b⟩ := (region_iff _ x).mp hx
    exact (region_iff _ x).mpr ⟨j a,b⟩
  · intro hx
    exact (region_iff _ x).mpr ⟨k hx,((region_iff _ x).mp hx).2⟩

theorem region_stein (h : SteinOpen A U) (l : List A.Global) : SteinOpen A (region A U l) := by
  induction l with
  | nil => exact h
  | cons s _ ih => exact stein_level ih s

def Good (A : Functions Y) (U V : Opens Y) :=
  SteinOpen A V ∧ ∃ l : List A.Global, V = region A U l

theorem Good.next (h : Good A O U) (s : A.Global) : Good A O (U ⊓ level A s) := by
  obtain ⟨a,l,rfl⟩ := h
  exact ⟨stein_level a s,s :: l,rfl⟩

theorem Good.le (h : Good A O U) : U ≤ O := by
  obtain ⟨_,l,rfl⟩ := h
  exact region_le _ _ _

/-- Finite intersections of global unit sublevels form a neighbourhood basis. -/
def LocalCuts (A : Functions Y) : Prop :=
  ∀ U : Opens Y, ∀ p ∈ U, ∃ l : List A.Global, p ∈ region A ⊤ l ∧ region A ⊤ l ≤ U

def tests (a : Atlas A) (c : LocalCuts A) (O : Opens Y) : Tests O where
  good := Good A O
  small := by
    intro V h p hp
    obtain ⟨T,i,hp',hs⟩ := a p V hp
    obtain ⟨l,hp'',hl⟩ := c T p hp'
    exact ⟨region A ⊤ l,hl.trans i,hp'',(region_eq l hl le_top) ▸ region_stein hs l,
      l,(region_eq l (hl.trans (i.trans h)) le_top).symm⟩

end Oka.Grauert.Cut
