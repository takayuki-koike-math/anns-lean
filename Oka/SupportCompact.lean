module

public import Oka.SupportPair
public import Oka.CutGuard

/-! Compactness on the positive Čech terms for a nested pair. No covering hypothesis is used here. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut.Supported
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Cech
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Map A B f} {sm : Montel.Smooth B}
variable {M : SheafOfModules.{0} A.R}
variable {U L : Opens X} {p : Y} {V W O : Opens Y}
variable {I : Type} {l : List I} {Ω Λ : I → Opens X} {n : ℕ}

theorem area_compact [T2Space X] [T2Space Y] (C : SteinPair A p) {l : List C.I} (k : W ≤ V)
    {K : Compacts V} (hk : Inside k K) (t : Pick l (n+1)) :
    IsCompact (closure (area C.small (pre f W) t : Set X)) ∧
      closure (area C.small (pre f W) t : Set X) ⊆ area C.large (pre f V) t := by
  rw [area_eq,area_eq]
  have e := closure_mono (show ((↑(pre f W ⊓ (indices t).inf C.small)) : Set X) ⊆
      ↑((indices t).inf C.small) from inter_subset_right)
  refine ⟨(C.intersect_compact _ (indices_nonempty t)).of_isClosed_subset isClosed_closure e,?_⟩
  have h : IsClosed (f ⁻¹' (Subtype.val '' (K : Set V))) :=
    (K.isCompact.image continuous_subtypeVal).isClosed.preimage f.hom.continuous
  have j : (↑(pre f W ⊓ (indices t).inf C.small) : Set X) ⊆
      f ⁻¹' (Subtype.val '' (K : Set V)) := fun x hx => ⟨_,hk ⟨f x,hx.1⟩,rfl⟩
  intro x hx
  obtain ⟨y,_,he⟩ := closure_minimal j h hx
  exact ⟨show f x ∈ V from he ▸ y.property,C.intersect_inside _ (e hx)⟩


def Input (sm : Montel.Smooth B) (C : SteinPair A p) (g : Map A B f)
    (M : SheafOfModules.{0} A.R) :=
  Nonempty (Data sm (first (C.reduction g M)) C.base)

variable [T2Space X] [T2Space Y]
variable {S : Sections sm g M}

theorem local_compact (C : SteinPair A p) {l : List C.I}
    (h : CompactOn C.large S) (hv : SteinOpen B V) (hw : SteinOpen B W)
    {k : W ≤ V} {K : Compacts V} (hk : Inside k K) (m : ℕ) :
    CompactMap (S.coSpace C.large l (m+1) V) (S.coSpace C.small l (m+1) W)
      (Cech.res C.le (pre_le f k)) := by
  let _ := Fintype.ofFinite (Pick l (m+1))
  refine family_compact (D := fun t => S.S (area C.large (pre f V) t))
    (T := fun t => S.S (area C.small (pre f W) t))
    (f := fun t => rest M (Cech.mono C.le (pre_le f k) t)) ?_
  intro t
  obtain ⟨hc,he⟩ := area_compact C k hk t
  exact h (inside_of_area _ _ t) _ (area_stein g C.bigStein hv t) (area_stein g C.smallStein hw t) hc he

theorem local_joint (R : Base sm) (C : SteinPair A p)
    (h : CompactOn C.large S) (hv : SteinOpen B V) (hw : SteinOpen B W)
    {k : W ≤ V} {K : Compacts V} (hk : Inside k K) :
    Joint R.H (S.fields C.large C.s.toList) (S.fields C.small C.s.toList)
      (first (C.reduction g M)) k := by
  refine ⟨R.compact k hv hw K hk,?_⟩
  intro n
  let l := C.s.toList
  change CompactMap (S.coProfile C.large l (index n) V).S (S.coProfile C.small l (index n) W).S
    (fun x => action (if index n = 0 then 0 else Cech.narrow g.ringMap C.le M l (index n))
      W (rst (Cech.sheaf g.ringMap M C.large l (index n)) k x))
  obtain ⟨m,e⟩ := positive n
  rw [Sections.coProfile_S,Sections.coProfile_S,e,ite_eq_right (Nat.succ_ne_zero _)]
  have eq : (fun x : Co M C.large (pre f V) l (m+1) =>
      Cech.res C.le le_rfl (Cech.res le_rfl (pre_le f k) x)) =
      Cech.res C.le (pre_le f k) :=
    funext fun _ => res_res _ _ _ _ _
  exact eq.symm ▸ local_compact (l := l) C h hv hw hk m

theorem local_input (R : Base sm) (C : SteinPair A p) (h : CompactOn C.large S) (d : DivisionOn C.large S) :
    Input sm C g M :=
  ⟨⟨R.H,_,_,S.relative C.le,local_divide R d C.bigStein,
    fun _ hv hw _ hk => local_joint R C h hv.1 hw.1 hk⟩⟩


end Oka.Grauert.Cut.Supported
