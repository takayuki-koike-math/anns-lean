module

public import ANNS.ChapterIII.CupRelativeSplit
public import ANNS.ChapterIII.CupChartConvex

/-! # Reduced cycles on finite unions of convex coordinate sets

For a union of N convex opens in one display, the reduced integral homology
vanishes in degrees ≥ N-1. In degree N-2 we exhibit a single integer relation
test for each pair of cycles. No hypothesis on nonempty intersections is used.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function TopologicalSpace
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup.LocalChains
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection Dolbeault.ScalarForms
open ChartedSubdivision SubcomplexChains ANNS.Integral.SimplicialCochains
variable {M : TopCat.{0}} {A : Atlas M} {p q n : ℕ} {U V : Set M}

def aug (A : Atlas M) (p : ℕ) : C A p →ₗ[ℤ] ℤ := ev fun _ => 1

def Reduced (z : C A p) : Prop := NoBoundary z ∧ (p = 0 → aug A p z = 0)

def Bounds (U : Set M) (z : C A p) : Prop := ∃ b ∈ loc A U (p+1), d p b = z

def Vanish (A : Atlas M) (U : Set M) (p : ℕ) : Prop :=
  ∀ z ∈ loc A U p, Reduced z → Bounds U z

/-- For any two reduced cycles there are integer weights such that every integral
combination annihilated by these weights bounds in the same set. -/
def OneRow (A : Atlas M) (U : Set M) (p : ℕ) : Prop :=
  ∀ x ∈ loc A U p, Reduced x → ∀ y ∈ loc A U p, Reduced y →
    ∃ i j : ℤ, ∀ a b : ℤ, a*i + b*j = 0 → Bounds U (a • x + b • y)

theorem aug_gen (s : (Space A) _⦋p⦌) : aug A p (generator s) = 1 :=
  ev_gen (fun _ => (1 : ℤ)) s

theorem aug_d (z : C A 1) : aug A 0 (d 0 z) = 0 := by
  have he : (aug A 0).comp (d 0) = 0 := by
    apply SimplicialChains.linearMap_ext
    intro s
    change aug A 0 (((integerComplex (Space A)).d 1 0).hom (generator s)) = 0
    rw [generator,chain_boundary_generator,Fin.sum_univ_two,map_add,map_zsmul,map_zsmul]
    change (-1 : ℤ)^((0 : Fin 2).val) • aug A 0 (generator _) +
      (-1 : ℤ)^((1 : Fin 2).val) • aug A 0 (generator _) = 0
    rw [aug_gen,aug_gen]
    norm_num
  exact DFunLike.congr_fun he z

theorem reduced_d (z : C A (p+1)) : Reduced (d p z) := by
  refine ⟨closed_d z,fun e => ?_⟩
  subst p
  exact aug_d z

theorem reduced_succ {z : C A (p+1)} (h : d p z = 0) : Reduced z :=
  ⟨(closed_succ _).mpr h, fun e => (Nat.succ_ne_zero p e).elim⟩

theorem reduced_zero {z : C A 0} (h : aug A 0 z = 0) : Reduced z :=
  ⟨fun m e => (Nat.succ_ne_zero m e.symm).elim,fun _ => h⟩

theorem convex_vanish (a : (line A).Display) (hu : U ⊆ a.base)
    (hc : Convex ℝ (a.e '' U)) (p : ℕ) : Vanish A U p :=
  fun z hz h => convex_fill U a hu hc z hz h.1 h.2

theorem loc_zsmul (a : ℤ) {z : C A p} (hz : z ∈ loc A U p) : a • z ∈ loc A U p :=
  (loc A U p).toAddSubgroup.zsmul_mem hz a

namespace ConvexCover

/-- For a cycle of positive degree, splitting it over the two opens gives
a lower-degree cycle in their intersection. -/
structure Pieces (U V : Set M) (z : C A (p+1)) where
  x : C A (p+1)
  y : C A (p+1)
  c : C A (p+2)
  hx : x ∈ loc A U (p+1)
  hy : y ∈ loc A V (p+1)
  hc : c ∈ loc A (U ∪ V) (p+2)
  decomp : z = x + y + d (p+1) c
  cancel : d p x + d p y = 0

theorem pieces (hu : IsOpen U) (hv : IsOpen V) {z : C A (p+1)}
    (hz : z ∈ loc A (U ∪ V) (p+1)) (h : Reduced z) : Nonempty (Pieces U V z) := by
  have he := (closed_succ z).mp h.1
  obtain ⟨x,hx,y,hy,c,hc,e⟩ := split_chain hu hv hz (by rw [he]; exact zero_mem _)
  refine ⟨⟨x,y,c,hx,hy,hc,e,?_⟩⟩
  rwa [e,map_add,map_add,dd,add_zero] at he

namespace Pieces

variable {z w : C A (p+1)} (s : Pieces U V z) (t : Pieces U V w)

theorem cut_mem : d p s.x ∈ loc A (U ∩ V) p := by
  refine loc_inter (loc_d s.hx) ?_
  rw [eq_neg_of_add_eq_zero_left s.cancel]
  exact Submodule.neg_mem _ (loc_d s.hy)

/-- Correct both halves by the same filling of the common boundary. -/
theorem fill (hu : Vanish A U (p+1)) (hv : Vanish A V (p+1))
    (h : Bounds (U ∩ V) (d p s.x)) : Bounds (U ∪ V) z := by
  obtain ⟨b,hb,he⟩ := h
  obtain ⟨r,hr,er⟩ := hu (s.x - b) (Submodule.sub_mem _ s.hx (mono inter_subset_left hb))
    (reduced_succ (by rw [map_sub,he,sub_self]))
  obtain ⟨l,hl,el⟩ := hv (b + s.y) (Submodule.add_mem _ (mono inter_subset_right hb) s.hy)
    (reduced_succ (by rw [map_add,he,s.cancel]))
  refine ⟨r + l + s.c,Submodule.add_mem _ (Submodule.add_mem _
    (mono subset_union_left hr) (mono subset_union_right hl)) s.hc,?_⟩
  refine Eq.trans ?_ s.decomp.symm
  rw [map_add,map_add,er,el]
  abel

def combine (a b : ℤ) : Pieces U V (a • z + b • w) where
  x := a • s.x + b • t.x
  y := a • s.y + b • t.y
  c := a • s.c + b • t.c
  hx := Submodule.add_mem _ (loc_zsmul a s.hx) (loc_zsmul b t.hx)
  hy := Submodule.add_mem _ (loc_zsmul a s.hy) (loc_zsmul b t.hy)
  hc := Submodule.add_mem _ (loc_zsmul a s.hc) (loc_zsmul b t.hc)
  decomp := by
    refine (congrArg₂ (fun x y : C A (p+1) => a • x + b • y) s.decomp t.decomp).trans ?_
    simp only [map_add,map_zsmul,zsmul_add]
    abel
  cancel := by
    simp only [map_add,map_zsmul,eq_neg_of_add_eq_zero_left s.cancel,
      eq_neg_of_add_eq_zero_left t.cancel,zsmul_neg]
    abel

theorem combo_cut (a b : ℤ) :
    d p (s.combine t a b).x = a • d p s.x + b • d p t.x := by
  change d p (a • s.x + b • t.x) = _
  rw [map_add,map_zsmul,map_zsmul]

end Pieces

theorem vanish_union (hu : IsOpen U) (hv : IsOpen V) (h₁ : Vanish A U (p+1))
    (h₂ : Vanish A V (p+1)) (h₃ : Vanish A (U ∩ V) p) : Vanish A (U ∪ V) (p+1) := by
  intro z hz h
  obtain ⟨s⟩ := pieces hu hv hz h
  exact s.fill h₁ h₂ (h₃ _ s.cut_mem (reduced_d _))

theorem row_union (hu : IsOpen U) (hv : IsOpen V) (h₁ : Vanish A U (p+1))
    (h₂ : Vanish A V (p+1)) (h₃ : OneRow A (U ∩ V) p) : OneRow A (U ∪ V) (p+1) := by
  intro z hz h w hw k
  obtain ⟨s⟩ := pieces hu hv hz h
  obtain ⟨t⟩ := pieces hu hv hw k
  obtain ⟨i,j,hij⟩ := h₃ _ s.cut_mem (reduced_d _) _ t.cut_mem (reduced_d _)
  refine ⟨i,j,fun a b e => (s.combine t a b).fill h₁ h₂ ?_⟩
  rw [Pieces.combo_cut]
  exact hij a b e

/-- Every degree-zero generator already lies in one of the two subsets. -/
theorem split_zero (z : C A 0) (h : z ∈ loc A (U ∪ V) 0) :
    ∃ x ∈ loc A U 0, ∃ y ∈ loc A V 0, z = x + y := by
  have hs : loc A (U ∪ V) 0 ≤ loc A U 0 ⊔ loc A V 0 := by
    apply loc_le
    intro s hs
    let x : SimplexCategory.toTop.{0}.obj ⦋0⦌ := Classical.choice inferInstance
    have he (y : SimplexCategory.toTop.{0}.obj ⦋0⦌) : s.val.down.hom y = s.val.down.hom x := by
      rw [(realize s).choose_spec.2.2,(realize s).choose_spec.2.2]
      exact congrArg (realize s).choose (Subsingleton.elim _ _)
    rcases hs x with h|h
    · exact Submodule.mem_sup_left (gen_loc (s:=s) fun y => (he y).symm ▸ h)
    · exact Submodule.mem_sup_right (gen_loc (s:=s) fun y => (he y).symm ▸ h)
  obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp (hs h)
  exact ⟨x,hx,y,hy,e.symm⟩

theorem row_zero (hu : Vanish A U 0) (hv : Vanish A V 0) : OneRow A (U ∪ V) 0 := by
  intro z hz h w hw k
  obtain ⟨x,hx,y,hy,rfl⟩ := split_zero z hz
  obtain ⟨x',hx',y',hy',rfl⟩ := split_zero w hw
  refine ⟨aug A 0 x,aug A 0 x',?_⟩
  intro a b e
  have ex : aug A 0 (a • x + b • x') = 0 := by
    rw [map_add,map_zsmul,map_zsmul]
    simpa only [zsmul_eq_mul,Int.cast_id] using e
  have ey : aug A 0 (a • y + b • y') = 0 := by
    have y1 := h.2 rfl
    have y2 := k.2 rfl
    rw [map_add] at y1 y2
    rw [map_add,map_zsmul,map_zsmul,eq_neg_of_add_eq_zero_right y1,
      eq_neg_of_add_eq_zero_right y2,smul_neg,smul_neg,← neg_add,← map_zsmul,← map_zsmul,
      ← map_add,ex,neg_zero]
  obtain ⟨r,hr,er⟩ := hu _ (Submodule.add_mem _ (loc_zsmul a hx)
    (loc_zsmul b hx')) (reduced_zero ex)
  obtain ⟨l,hl,el⟩ := hv _ (Submodule.add_mem _ (loc_zsmul a hy)
    (loc_zsmul b hy')) (reduced_zero ey)
  refine ⟨r + l,Submodule.add_mem _ (mono subset_union_left hr) (mono subset_union_right hl),?_⟩
  rw [map_add,er,el,zsmul_add,zsmul_add]
  abel

theorem single_union (W : Fin 1 → Set M) : (⋃ i,W i) = W 0 := by
  ext x
  rw [mem_iUnion]
  exact ⟨fun ⟨i,h⟩ => (Subsingleton.elim i 0) ▸ h,fun h => ⟨0,h⟩⟩

theorem peel (W : Fin (n+1) → Set M) :
    (⋃ i,W i) = (⋃ i : Fin n,W i.succ) ∪ W 0 := by
  ext x
  simp only [mem_iUnion,mem_union]
  constructor
  · rintro ⟨i,hi⟩
    cases i using Fin.cases with
    | zero => exact Or.inr hi
    | succ i => exact Or.inl ⟨i,hi⟩
  · rintro (⟨i,hi⟩|h)
    · exact ⟨i.succ,hi⟩
    · exact ⟨0,h⟩

theorem inter_display (a : (line A).Display)
    (hu : IsOpen U ∧ U ⊆ a.base ∧ Convex ℝ (a.e '' U))
    (hv : IsOpen V ∧ V ⊆ a.base ∧ Convex ℝ (a.e '' V)) :
    IsOpen (U ∩ V) ∧ U ∩ V ⊆ a.base ∧ Convex ℝ (a.e '' (U ∩ V)) := by
  refine ⟨hu.1.inter hv.1,inter_subset_left.trans hu.2.1,?_⟩
  have hi : a.e '' (U ∩ V) = (a.e '' U) ∩ (a.e '' V) := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,hz⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,⟨y,hz,rfl⟩⟩
    · rintro ⟨⟨y,hy,rfl⟩,⟨z,hz,e⟩⟩
      have ez : z = y := a.e.injOn (a.source (hv.2.1 hz)) (a.source (hu.2.1 hy)) e
      exact ⟨y,⟨hy,ez ▸ hz⟩,rfl⟩
  rw [hi]
  exact hu.2.2.inter hv.2.2

end ConvexCover

open ConvexCover

/-- For n+1 coordinate-convex opens in a common display, all reduced
integral cycles of degree at least n bound within the union. -/
theorem vanish_cover (a : (line A).Display) (V : Fin (n+1) → Set M)
    (hv : ∀ i,IsOpen (V i) ∧ V i ⊆ a.base ∧ Convex ℝ (a.e '' V i)) (hq : n ≤ q) :
    Vanish A (⋃ i,V i) q := by
  induction n generalizing q with
  | zero =>
    rw [single_union]
    exact convex_vanish a (hv 0).2.1 (hv 0).2.2 _
  | succ n ih =>
    cases q with
    | zero => omega
    | succ q =>
      rw [peel]
      refine vanish_union (isOpen_iUnion fun i => (hv i.succ).1) (hv 0).1
        (ih (fun i => V i.succ) (fun i => hv i.succ) (by omega))
        (convex_vanish a (hv 0).2.1 (hv 0).2.2 _) ?_
      rw [iUnion_inter]
      exact ih (fun i => V i.succ ∩ V 0) (fun i => inter_display a (hv i.succ) (hv 0))
        (Nat.le_of_succ_le_succ hq)

/-- The next degree down has one integer relation test for every pair.
The conclusion allows the homology to vanish. -/
theorem row_cover (a : (line A).Display) (V : Fin (n+2) → Set M)
    (hv : ∀ i,IsOpen (V i) ∧ V i ⊆ a.base ∧ Convex ℝ (a.e '' V i)) :
    OneRow A (⋃ i,V i) n := by
  induction n with
  | zero =>
    rw [peel,single_union]
    exact row_zero (convex_vanish a (hv _).2.1 (hv _).2.2 _)
      (convex_vanish a (hv 0).2.1 (hv 0).2.2 _)
  | succ n ih =>
    rw [peel]
    refine row_union (isOpen_iUnion fun i => (hv i.succ).1) (hv 0).1
      (vanish_cover a (fun i : Fin (n+2) => V i.succ) (fun i => hv i.succ) le_rfl)
      (convex_vanish a (hv 0).2.1 (hv 0).2.2 _) ?_
    rw [iUnion_inter]
    exact ih (fun i => V i.succ ∩ V 0) (fun i => inter_display a (hv i.succ) (hv 0))

end ANNS.ChapterIII.IntersectionCup.LocalChains
