module

public import ANNS.ChapterIII.SteinFactorization
public import ANNS.ChapterIII.ProductAtlas
public import ANNS.ChapterIII.ComplexModels
public import ANNS.ChapterIII.ProjectiveConnected
public import ANNS.ChapterIII.PlaneAndDisk

/-! # ANNS v1.2, p. 510. Stein factorization for two projective lines over a disk

The discrete label distinguishes the two copies of the projective line.
The second map is the trivial two-sheeted covering. The first map is
checked on the structure sheaves over every open of the intermediate space.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 190000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set Atlas
open scoped Topology Classical LinearAlgebra.Projectivization

namespace DiskExample

/-- The two labels, with their zero-dimensional complex structure. -/
def labels : Atlas Bool where
  chart i := ⟨0,{
    toFun := fun _ ↦ 0
    invFun := fun _ ↦ i
    source := {i}
    target := univ
    map_source' := fun _ _ ↦ mem_univ _
    map_target' := fun _ _ ↦ rfl
    left_inv' := fun _ h ↦ (mem_singleton_iff.mp h).symm
    right_inv' := fun _ _ ↦ Subsingleton.elim _ _
    continuousOn_toFun := continuousOn_const
    continuousOn_invFun := continuousOn_const
    open_source := isOpen_discrete _
    open_target := isOpen_univ }⟩
  mem _ := rfl
  transition _ _ _ _ _ := ⟨continuousAt_id,analyticAt_const⟩

abbrev P := ℙ ℂ (H 2)
abbrev D := ↥Tangent.disk
abbrev X := (Bool × P) × D
abbrev Y := Bool × D
abbrev L : Atlas P := ProjectiveAtlas.standard 1
abbrev B : Atlas D := Tangent.diskAtlas
abbrev A : Atlas X := (labels.prod L).prod B
abbrev M : Atlas Y := labels.prod B

theorem spaces : IsComplexSpace A.object ∧ IsComplexSpace M.object ∧ IsComplexSpace B.object := by
  let : SecondCountableTopology P := ProjectiveAtlas.countable
  exact ⟨example_2_31_i A.manifold, example_2_31_i M.manifold, example_2_31_i B.manifold⟩

theorem dimensions : PureDim A.object 2 ∧ PureDim M.object 1 ∧ PureDim B.object 1 := by
  have h : labels.Pure 0 := fun _ ↦ rfl
  have p : L.Pure 1 := ProjectiveAtlas.pure _
  exact ⟨(A.pure_iff).mpr (Atlas.prod_pure (Atlas.prod_pure h p) Tangent.disk_pure),
    (M.pure_iff).mpr (Atlas.prod_pure h Tangent.disk_pure), (B.pure_iff).mpr Tangent.disk_pure⟩

/-- Collapse a projective line without changing the label or the point of the disk. -/
def drop (x : X) : Y := (x.1.1,x.2)

/-- Fix the projective coordinate over both disks. -/
def lift (p : P) (y : Y) : X := ((y.1,p),y.2)

private theorem const_regular {T U : Type} [TopologicalSpace T] [TopologicalSpace U]
    (C : Atlas T) (E : Atlas U) (u : U) : C.Regular E (fun _ ↦ u) :=
  fun x ↦ ⟨continuousAt_const,by
    change AnalyticAt ℂ (fun _ : H (C.chart x).dim ↦ (E.chart u).e u) ((C.chart x).e x)
    exact analyticAt_const⟩

theorem drop_regular : A.Regular M drop :=
  fun x ↦ ((labels.fst L _).comp ((labels.prod L).fst B x)).pair ((labels.prod L).snd B x)

theorem lift_regular (p : P) : M.Regular A (lift p) :=
  fun y ↦ ((labels.fst B y).pair (const_regular M L p y)).pair (labels.snd B y)

theorem slice_regular (y : Y) : L.Regular A (fun p ↦ lift p y) :=
  fun p ↦ ((const_regular L labels y.1 p).pair (identity L p)).pair (const_regular L B y.2 p)

def π : A.object ⟶ M.object := morphism drop_regular
def ν : M.object ⟶ B.object := morphism (labels.snd B)
def f : A.object ⟶ B.object := morphism ((labels.prod L).snd B)

theorem factor : π ≫ ν = f := (comp_morphism drop_regular (labels.snd B)).symm

theorem lift_drop (x : X) : lift x.1.2 (drop x) = x := rfl

theorem drop_lift (p : P) (y : Y) : drop (lift p y) = y := rfl

theorem compact_line_constant {g : P → ℂ} (hg : ∀ p, L.Good g p) (p q : P) : g p = g q := by
  let : ConnectedSpace P := ProjectiveAtlas.standard_connected 1
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (hg x).continuousAt
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.norm.continuousOn
  have hcl : IsClosed {x | g x = g a} := isClosed_eq hc continuous_const
  have hop : IsOpen {x | g x = g a} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change g x = g a at hx
    let c := (L.chart x).e
    have hm : IsLocalMax (norm ∘ (g ∘ c.symm)) (c x) := by
      filter_upwards with w
      change ‖g (c.symm w)‖ ≤ ‖g (c.symm (c x))‖
      rw [c.left_inv (L.mem x),hx]
      exact ha (mem_univ _)
    have hd : AnalyticAt ℂ (g ∘ c.symm) (c x) := hg x
    have he := Complex.eventually_eq_of_isLocalMax_norm
      (hd.eventually_analyticAt.mono fun _ hz ↦ hz.differentiableAt) hm
    filter_upwards [(c.continuousAt (L.mem x)).eventually he,
      c.eventually_left_inverse (L.mem x)] with z hz hz'
    change g (c.symm (c z)) = g (c.symm (c x)) at hz
    rwa [hz',c.left_inv (L.mem x),hx] at hz
  have hu := IsClopen.eq_univ ⟨hcl,hop⟩ (show {x | g x = g a}.Nonempty from ⟨a,rfl⟩)
  have ht (x : P) : g x = g a := show x ∈ {x | g x = g a} from by rw [hu]; exact mem_univ x
  exact (ht p).trans (ht q).symm

/-- The open set lying over an arbitrary open subset of the two disks. -/
abbrev above (U : Opens Y) : Opens X :=
  ⟨drop ⁻¹' U, U.isOpen.preimage drop_regular.continuous⟩

/-- Restriction to one chosen point of each projective line. -/
def read (p : P) (U : Opens Y) (s : A.Ring (above U)) : M.Ring U :=
  ofGood M U (Atlas.extend s ∘ lift p) fun y hy ↦
    (extend_good s (x := lift p y) hy).comp (lift_regular p y)

theorem read_value (p : P) (U : Opens Y) (s : A.Ring (above U)) (y : U) :
    (read p U s).val y = s.val ⟨lift p y,y.property⟩ :=
  extend_eq s ⟨lift p y,y.property⟩

theorem independent (p q : P) (U : Opens Y) (s : A.Ring (above U)) :
    read p U s = read q U s := by
  apply Subtype.ext
  funext y
  exact compact_line_constant (g := fun z ↦ Atlas.extend s (lift z y))
    (fun z ↦ (extend_good s (x := lift z y) y.property).comp
      (F := fun t ↦ lift t y) (slice_regular y z)) p q

theorem sections (U : Opens Y) : Function.Bijective (π.val.c.app (op U)) := by
  let : ConnectedSpace P := ProjectiveAtlas.standard_connected 1
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  refine ⟨?_,?_⟩
  · intro s t he
    apply Subtype.ext
    funext y
    have k := congrArg (fun r : A.Ring (above U) ↦ r.val ⟨lift p y,y.property⟩) he
    exact k
  · intro s
    change A.Ring (above U) at s
    refine ⟨read p U s,?_⟩
    change (show A.Ring (above U) from π.val.c.app (op U) (read p U s)) = s
    apply Subtype.ext
    funext x
    change (read p U s).val ⟨drop x,x.property⟩ = s.val x
    rw [independent p x.val.1.2 U s,read_value]
    rfl

theorem structure_iso : IsIso (structureMap π) :=
  (iso_iff_bijective π).mpr sections

theorem fiber_eq (y : Y) : drop ⁻¹' {y} = range (fun p : P ↦ lift p y) := by
  ext x
  constructor
  · intro h
    change drop x = y at h
    exact ⟨x.1.2,h ▸ lift_drop x⟩
  · rintro ⟨p,rfl⟩
    exact drop_lift p y

/-- Each of the fibers is parametrized by the indicated copy of projective space. -/
def fiberHomeomorph (y : Y) : P ≃ₜ (drop ⁻¹' {y}) where
  toFun p := ⟨lift p y,drop_lift p y⟩
  invFun x := x.val.1.2
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    have he : drop x.val = y := x.property
    exact (congrArg (lift x.val.1.2) he.symm).trans (lift_drop x.val)
  continuous_toFun := (slice_regular y).continuous.subtype_mk _
  continuous_invFun := continuous_snd.comp (continuous_fst.comp continuous_subtypeVal)

theorem connected (y : Y) : IsConnected (drop ⁻¹' {y}) := by
  let : ConnectedSpace P := ProjectiveAtlas.standard_connected 1
  rw [fiber_eq]
  exact isConnected_range (slice_regular y).continuous

theorem onto : Function.Surjective drop := by
  let : ConnectedSpace P := ProjectiveAtlas.standard_connected 1
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  exact fun y ↦ ⟨lift p y,drop_lift p y⟩

theorem proper : IsProperMap drop := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨drop_regular.continuous,?_⟩
  intro K hk
  let e : P × Y → X := fun t ↦ lift t.1 t.2
  have he : Continuous e := by unfold e lift; fun_prop
  have h : drop ⁻¹' K = e '' (univ ×ˢ K) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x.1.2,drop x),⟨mem_univ _,hx⟩,lift_drop x⟩
    · rintro ⟨⟨p,y⟩,⟨_,hy⟩,rfl⟩
      exact hy
  rw [h]
  exact (isCompact_univ.prod hk).image he

theorem two_sheets : Ramification.Sheets (Prod.snd : Y → D) univ 2 := by
  intro z _
  have h : (Prod.snd : Y → D) ⁻¹' {z} = range (fun i : Bool ↦ (i,z)) := by
    ext ⟨i,w⟩
    exact ⟨fun (e : w = z) ↦ ⟨i,e ▸ rfl⟩,fun ⟨_,h⟩ ↦ (congrArg Prod.snd h).symm⟩
  rw [h]
  refine ⟨finite_range _,?_⟩
  rw [Set.ncard_range_of_injective (fun _ _ he ↦ congrArg Prod.fst he),Nat.card_eq_fintype_card]
  rfl

theorem finite : Ramification.FiniteMap ν := by
  refine ⟨?_,fun y ↦ (two_sheets y (mem_univ _)).1⟩
  change IsProperMap (Prod.snd : Y → D)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_snd,?_⟩
  intro K hk
  have he : (Prod.snd : Y → D) ⁻¹' K = univ ×ˢ K := by ext; simp
  rw [he]
  exact isCompact_univ.prod hk

theorem projection_proper : IsProperMap f.val.base :=
  finite.1.comp proper

/-- The two disks are globally trivialized by the label. -/
def trivialization : Bundle.Trivialization Bool (Prod.snd : Y → D) where
  toOpenPartialHomeomorph := (Homeomorph.prodComm Bool D).toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := univ_prod_univ.symm
  proj_toFun _ _ := rfl

theorem sheet_regular (i : Bool) : B.Regular M (fun z ↦ (i,z)) :=
  fun z ↦ (const_regular B labels i z).pair (identity B z)

theorem unramified : Ramification.UnramifiedOn M B Prod.snd univ := by
  refine ⟨isOpen_univ,IsCoveringMapOn.mk _ _ (fun _ ↦ Bool)
    (fun _ ↦ trivialization) (fun _ ↦ mem_univ _),?_⟩
  intro y _
  refine ⟨labels.snd B y,fun z ↦ (y.1,z),sheet_regular y.1 _,?_,Eventually.of_forall fun _ ↦ rfl⟩
  filter_upwards [(continuous_fst.continuousAt (x := y)).eventually
    ((isOpen_discrete {y.1}).mem_nhds (mem_singleton y.1))] with w hw
  exact Prod.ext (mem_singleton_iff.mp hw).symm rfl

theorem factorization : IsFactorization f π ν :=
  ⟨spaces.2.1,factor,proper,onto,connected,finite,structure_iso⟩

/-- Both inclusions of the disk are right inverses in the category of locally ringed
spaces over the complex numbers. -/
theorem on_sheet (i : Bool) : morphism (sheet_regular i) ≫ ν = 𝟙 B.object :=
  (comp_morphism (sheet_regular i) (labels.snd B)).symm.trans (id_morphism B)

/-- The illustration directly after Theorem III.2.170 on p. 510. -/
theorem example_2_170 :
    IsProperMap f.val.base ∧ IsFactorization f π ν ∧
    (∀ y : Y, drop ⁻¹' {y} = range (fun p : P ↦ lift p y)) ∧
    Ramification.UnramifiedOn M B Prod.snd univ ∧
    Ramification.Sheets (Prod.snd : Y → D) univ 2 ∧
    ∀ i : Bool, morphism (sheet_regular i) ≫ ν = 𝟙 B.object :=
  ⟨projection_proper,factorization,fiber_eq,unramified,two_sheets,on_sheet⟩

end DiskExample

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization
