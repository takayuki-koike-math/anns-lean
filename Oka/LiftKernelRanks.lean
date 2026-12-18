module

public import Oka.LiftKernelDimension

/-! Rank control near a point where all relations in the residue field lift to the local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}
variable [Fintype I] [Fintype J] [Fintype K]

def rowRank (D : Thickening S B) (v : I → Row S J U) : Y → ℕ :=
  rankAt B (LocalRank.relations D v)

omit [Fintype I] [Fintype J] in
theorem rowRank_on (v : I → Row S J U) (hp : p ∈ U) :
    rowRank D v p = (LocalRank.evaluated D v ⟨p,hp⟩).rank :=
  rank_on _ ⟨p,hp⟩

theorem rowRank_lower (v : I → Row S J U) (hp : p ∈ U) :
    ∀ᶠ y in 𝓝 p, rowRank D v p ≤ rowRank D v y :=
  rank_lower _ hp

def LiftsAt (D : Thickening S B) (v : I → Row S J U) (p : Y) : Prop :=
  let _ := StalkRing.ring D p
  ∀ hp : p ∈ U, KernelLift (maximal D p) (matrix D v hp)

variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)
variable (hr : Coherent S (SheafOfModules.unit S))
include hc hr

theorem kernel_ranks (v : I → Row S J U) (hp : p ∈ U) :
    ∃ (V : Opens Y) (_ : V ≤ U) (_ : p ∈ V) (L : Type) (_ : Fintype L) (t : L → Row S I V),
      ∀ y ∈ V, rowRank D t y + rowRank D v y ≤ Fintype.card I ∧
        (LiftsAt D v y ↔ rowRank D t y + rowRank D v y = Fintype.card I) := by
  obtain ⟨V,i,hv,L,fL,t,h⟩ := kernel_rows D hr v hp
  refine ⟨V,i,hv,L,fL,t,?_⟩
  intro y hy
  let _ := StalkRing.ring D y
  have e : (StalkRing.eval D y).comp (StalkModule.constants c y) = RingHom.id ℂ :=
    RingHom.ext (LocalRank.evaluate D c y b hc)
  have a : LiftsAt D v y ↔ KernelLift (maximal D y) (matrix D v (i hy)) :=
    ⟨fun k => k (i hy),fun k _ => k⟩
  rw [a,rowRank_on D t hy,rowRank_on D v (i hy),← rank,← rank (LocalRank.evaluated D v _)]
  exact relation_dimension e (h ⟨y,hy⟩) (evaluation D t hy) (evaluation D v (i hy))

theorem ranks_near (v : I → Row S J U) (hp : p ∈ U) (l : LiftsAt D v p) :
    ∀ᶠ y in 𝓝 p, rowRank D v y = rowRank D v p ∧ LiftsAt D v y := by
  obtain ⟨V,i,hv,L,fL,t,h⟩ := kernel_ranks D c b hc hr v hp
  have e := (h p hv).2.mp l
  filter_upwards [V.isOpen.mem_nhds hv,rowRank_lower D t hv,rowRank_lower D v hp]
    with y hy ht ha
  have u := (h y hy).1
  exact ⟨by omega,(h y hy).2.mpr (by omega)⟩
end Oka.Grauert.Perfect
