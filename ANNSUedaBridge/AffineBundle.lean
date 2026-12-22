module

public import ANNS.ChapterIII.FlatTransitionPrimitive
public import ANNS.ChapterIII.ComplexLineAtlas
public import ANNS.ChapterIII.ProductAtlas

/-! # ANNS V.4.10. Affine coordinates with unitary flat linear part. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

/-- A holomorphic affine line bundle, expressed in unitary flat frames of its
linear part. No normalization of the translations, or choice of a (smooth or
harmonic) section, enters the definition. -/
structure Bundle (A : Atlas X) (B : Atlas Y) (J : Type) where
  π : Y → X
  reg : B.Regular A π
  U : J → Opens X
  cover : iSup U = ⊤
  chart : J → OpenPartialHomeomorph Y (X × ℂ)
  source : ∀ i, (chart i).source = π ⁻¹' (U i : Set X)
  target : ∀ i, (chart i).target = (U i : Set X) ×ˢ univ
  base : ∀ i y, π y ∈ U i → (chart i y).1 = π y
  good : ∀ i y, π y ∈ U i → B.Good (fun z => (chart i z).2) y
  inv : ∀ i x w, x ∈ U i → (A.prod line).RegularAt B (chart i).symm (x,w)
  ρ : J → J → X → ℂ
  flat : Flat U ρ
  a : J → J → X → ℂ
  change : ∀ i j y, π y ∈ U i → π y ∈ U j →
    (chart i y).2 = ρ i j (π y) * (chart j y).2 + a i j (π y)

namespace Bundle
variable (D : Bundle A B J) {i j : J} {x : X} {y : Y}

def w (i : J) (y : Y) : ℂ := (D.chart i y).2
def put (i : J) (x : X) (z : ℂ) := (D.chart i).symm (x,z)

theorem covers (x : X) : ∃ i, x ∈ D.U i := by
  have h : x ∈ iSup D.U := by rw [D.cover]; trivial
  exact Opens.mem_iSup.mp h

theorem member (hx : x ∈ D.U i) (z : ℂ) : (x,z) ∈ (D.chart i).target := by
  rw [D.target]
  exact ⟨hx,trivial⟩

theorem proj (hx : x ∈ D.U i) (z : ℂ) : D.π (D.put i x z) = x := by
  have h := (D.chart i).map_target (D.member hx z)
  rw [D.source] at h
  exact (D.base i _ h).symm.trans (congrArg Prod.fst ((D.chart i).right_inv (D.member hx z)))

theorem coord (hx : x ∈ D.U i) (z : ℂ) : D.w i (D.put i x z) = z :=
  congrArg Prod.snd ((D.chart i).right_inv (D.member hx z))

theorem recover (hy : D.π y ∈ D.U i) : D.put i (D.π y) (D.w i y) = y := by
  have h : y ∈ (D.chart i).source := by rw [D.source]; exact hy
  have he : (D.π y,D.w i y) = (D.chart i) y := Prod.ext (D.base i y hy).symm rfl
  unfold put
  rw [he]
  exact (D.chart i).left_inv h

theorem surj : Surjective D.π := by
  intro x
  obtain ⟨i,hi⟩ := D.covers x
  exact ⟨_,D.proj hi 0⟩

theorem transition (hi : D.π y ∈ D.U i) (hj : D.π y ∈ D.U j) :
    D.w i y = D.ρ i j (D.π y) * D.w j y + D.a i j (D.π y) := D.change i j y hi hj

theorem lift {Z : Type} [TopologicalSpace Z] {C : Atlas Z} {p : Z}
    {f : Z → X} {g : Z → ℂ} (hf : C.RegularAt A f p) (hg : C.Good g p)
    (h : f p ∈ D.U i) : C.RegularAt B (fun t => D.put i (f t) (g t)) p :=
  (D.inv i _ (g p) h).comp (F := fun t => (f t,g t)) (hf.pair (line_iff.mpr hg))

theorem translation : Holomorphic (A := A) D.U D.a := by
  intro i j x hi hj
  have h : A.RegularAt B (fun t => D.put j t 0) x :=
    D.lift (A.identity x) (show A.Good (fun _ => 0) x from analyticAt_const) hj
  have h' := D.good i (D.put j x 0) (by rwa [D.proj hj])
  apply (h'.comp (F := fun t => D.put j t 0) h).congr
  filter_upwards [(D.U i).isOpen.mem_nhds hi,(D.U j).isOpen.mem_nhds hj] with t ht hu
  change D.w i (D.put j t 0) = D.a i j t
  rw [D.transition (by rwa [D.proj hu]) (j := j) (by rwa [D.proj hu]),D.proj hu,
    D.coord hu,mul_zero,zero_add]

theorem cocycle : Cocycle D.U D.ρ D.a := by
  intro i j k x hi hj hk
  obtain ⟨y,rfl⟩ := D.surj x
  linear_combination D.transition hi hk - D.transition hi hj -
    D.ρ i j (D.π y) * D.transition hj hk - D.w k y * D.flat.chain i j k _ hi hj hk

/-- The translation cocycle always admits a pluriharmonic primitive on
a compact Kähler base, in the *original* frames. -/
theorem primitive [T2Space X] [CompactSpace X] {b : A.Pure n}
    (g : Fundamental.Metric b) (hg : g.Kahler) :
    ∃ s, Primitive A D.U D.ρ D.a s :=
  lemma_4_7_scalar g hg D.cover D.flat D.translation D.cocycle

end Bundle

end
end ANNS.ChapterV.Affine
