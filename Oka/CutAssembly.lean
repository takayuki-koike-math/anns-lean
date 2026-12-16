module

public import Oka.CutArea
public import Oka.GraphGrauert

/-! Assemble compactness and one-variable division for sections into the two estimates for ordinary Čech terms. -/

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


structure Base (sm : Montel.Smooth B) where
  H : Scalars sm
  compact : ∀ {V W : Opens Y} (k : W ≤ V), SteinOpen B V → SteinOpen B W →
    ∀ K : Compacts V, Inside k K → CompactMap (H.R V).S (H.R W).S (ρ B.R k)
  graph : ∀ {V : Opens Y}, SteinOpen B V → ∀ s : B.Global,
    Graph (H.R V).S (H.R (V ⊓ level B s)).S (coeffAxis (coord V s) (edgeLe V s))

theorem positive (n : ℕ) : ∃ m, index n = m+1 := by
  cases n with
  | zero => exact ⟨0,rfl⟩
  | succ n => exact ⟨n,rfl⟩

variable [T2Space X] [T2Space Y]
variable {S : Sections sm g M}

theorem sections_graph (h : Division S) (hs : ∀ i, SteinOpen A (Ω i))
    (hv : SteinOpen B V) (s : B.Global) (m : ℕ) :
    Graph (S.coSpace Ω l (m+1) V) (S.coSpace Ω l (m+1) (V ⊓ level B s))
      (termAxis (Cech.sheaf g.ringMap M Ω l (m+1)) (coord V s) (edgeLe V s)) := by
  let _ := Fintype.ofFinite (Pick l (m+1))
  rw [family_axis]
  exact family_graph (D := fun t => S.S (area Ω (pre f V) t))
    (T := fun t => S.S (area Ω (pre f (V ⊓ level B s)) t))
    (fun t => h _ (area_stein g hs hv t) _ (area_cut g Ω V s t))

theorem sections_divide (R : Base sm) (h : Division S)
    (hs : ∀ i, SteinOpen A (Ω i)) : Divides R.H (S.fields Ω l) O := by
  intro V hv s
  refine ⟨edge_unit _ _ _,R.graph hv.1 s,?_⟩
  intro n
  change Graph (S.coProfile Ω l (index n) V).S
    (S.coProfile Ω l (index n) (V ⊓ level B s)).S
    (termAxis (Cech.sheaf g.ringMap M Ω l (index n)) (coord V s) (edgeLe V s))
  rw [Sections.coProfile_S,Sections.coProfile_S]
  obtain ⟨m,e⟩ := positive n
  rw [e]
  exact sections_graph h hs hv.1 s m

theorem sections_compact (C : PairCover A f p) {l : List C.I}
    (h : CompactSections S) (hv : SteinOpen B V) (hw : SteinOpen B W)
    {k : W ≤ V} {K : Compacts V} (hk : Inside k K) (m : ℕ) :
    CompactMap (S.coSpace C.large l (m+1) V) (S.coSpace C.small l (m+1) W)
      (Cech.res C.le (pre_le f k)) := by
  let _ := Fintype.ofFinite (Pick l (m+1))
  refine family_compact (D := fun t => S.S (area C.large (pre f V) t))
    (T := fun t => S.S (area C.small (pre f W) t))
    (f := fun t => rest M (Cech.mono C.le (pre_le f k) t)) ?_
  intro t
  obtain ⟨hc,he⟩ := area_compact C k hk t
  exact h _ (area_stein g C.bigStein hv t) (area_stein g C.smallStein hw t) hc he

theorem joint (R : Base sm) (C : PairCover A f p)
    (h : CompactSections S) (hv : SteinOpen B V) (hw : SteinOpen B W)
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
  exact eq.symm ▸ sections_compact (l := l) C h hv hw hk m

theorem input (R : Base sm) (C : PairCover A f p) (h : CompactSections S) (d : Division S) :
    Input sm C g M :=
  ⟨⟨R.H,_,_,S.relative C.le,sections_divide R d C.bigStein,
    fun _ hv hw _ hk => joint R C h hv.1 hw.1 hk⟩⟩

end Oka.Grauert.Cut
