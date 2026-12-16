module

public import Oka.CutStein
public import Oka.PolydiscCoordinates

/-! Open subsets of finite coordinate spaces admit cut tests. Compact intermediate sets and chains of one-function cuts are constructed here. -/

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


theorem localCuts {I : Type} [Fintype I] (D : Opens (I → ℂ)) :
    LocalCuts (manifold (I → ℂ) D) := by
  intro U p hp
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (U.isOpen.mem_nhds hp)
  let f (i : I) (x : I → ℂ) := (x i - p.val i) / (r:ℂ)
  have h (i : I) : AnalyticOnNhd ℂ (f i) Set.univ := by
    intro x _
    let b : (I → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact ((b.analyticAt _).sub analyticAt_const).div analyticAt_const
      (Complex.ofReal_ne_zero.mpr hr.ne')
  let B := manifold (I → ℂ) D
  let u (i : I) : B.Global := sectionOfAnalytic D ⊤ (f i) (fun x _ => h _ x trivial)
  have hx (x : D) (i : I) : ‖B.val (u i) x‖ < 1 ↔ dist (x.val i) (p.val i) < r := by
    change ‖(x.val i - p.val i) / (r:ℂ)‖ < 1 ↔ _
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,
      div_lt_iff₀ hr,one_mul,dist_eq_norm]
  let l := (Finset.univ : Finset I).toList.map u
  have he (x : D) : x ∈ region B ⊤ l ↔ dist x.val p.val < r := by
    rw [region_iff,dist_pi_lt_iff hr]
    simp [l,hx]
  refine ⟨l,(he p).mpr (by simpa),fun x hx => hs ?_⟩
  exact (he x).mp hx

theorem nested [LocallyCompactSpace Y] (basis : Tests O)
    (j : V ≤ O) (hp : p ∈ V) : ∃ (W : Opens Y) (k : W ≤ V) (K : Compacts V),
      p ∈ W ∧ basis.good W ∧ Inside k K := by
  obtain ⟨L,hL,hp',e⟩ := exists_compact_subset V.isOpen hp
  let i : (⟨interior L,isOpen_interior⟩ : Opens Y) ≤ V :=
    fun _ h => e (interior_subset h)
  obtain ⟨W,k,hw,hg⟩ := basis.small (i.trans j) p hp'
  have hc : IsCompact ((Subtype.val : V → Y) ⁻¹' L) := by
    apply V.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff.mpr
    have eq : (Subtype.val : V → Y) '' (Subtype.val ⁻¹' L) = L :=
      Set.image_preimage_eq_of_subset (by rwa [Subtype.range_val])
    exact (congrArg IsCompact eq).mpr hL
  exact ⟨W,k.trans i,⟨_,hc⟩,hw,hg,fun x => show x.val ∈ L from interior_subset (show x.val ∈ interior L from k x.property)⟩

theorem edgeLe (V : Opens Y) (s : A.Global) : V ⊓ level A s ≤ V := inf_le_left

def coord (V : Opens Y) (s : A.Global) := ρ A.R (show V ≤ ⊤ from le_top) s

theorem edge_unit (A : Functions Y) (V : Opens Y) (s : A.Global) :
    UnitBound A (ρ A.R (edgeLe V s) (coord V s)) := by
  intro x
  rw [A.res,coord,A.res]
  exact x.property.2

variable {sm : Montel.Smooth A} {C D : Tower A.R}
variable {H : Scalars sm} {F : Fields sm C} {G : Fields sm D}

def Divides (H : Scalars sm) (F : Fields sm C) (O : Opens Y) : Prop :=
  ∀ {V : Opens Y}, Good A O V → ∀ s : A.Global, Edge H F (coord V s) (edgeLe V s)

theorem Divides.path (h : Divides H F O)
    (l : List A.Global) (hu : Good A O U) :
    Good A O (region A U l) ∧ Path (Good A O) H F U (region_le A U l) := by
  induction l with
  | nil => exact ⟨hu,.refl⟩
  | cons s _ ih => exact ⟨ih.1.next s,.step ih.2 ih.1 (h ih.1 s)⟩

theorem Divides.nested (h : Divides H F O) (hu : Good A O U)
    (hv : Good A O V) (i : V ≤ U) : Path (Good A O) H F U i := by
  obtain ⟨_,l,e⟩ := hv
  subst V
  have hs := (h.path l hu).2
  have eq := region_eq l i hu.le
  revert i
  rw [← eq]
  exact fun _ => hs

end Oka.Grauert.Cut
