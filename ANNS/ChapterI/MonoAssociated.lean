module

public import ANNS.ChapterI.MonoPathCover

/-! # The quotient map from the universal cover times the fiber
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Flat.PathAtlas

open AlgebraicTopology Path.Homotopic.Quotient
variable {X ι : Type*} [TopologicalSpace X] {b : X} (T : PathAtlas b ι)
  [LocallyPathConnectedSpace X]
variable {G F : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F] (ρ : Rep b G)

def associate (z : T.Cover × F) : (T.suspension ρ).TotalSpace (F := F) :=
  ⟨z.1.1,ρ (T.read z.1) • z.2⟩

theorem associate_chart (i : ι) (x : T.U i) (a : Deck b) (v : F) :
    T.associate ρ (T.universalDatum.chartLift i (x,a),v) =
      (T.suspension ρ).chartLift i (x,ρ a.ofTopology • v) := by
  change (⟨x.val,ρ (frameChange (T.s (T.index x) x) (T.s i x) * a.ofTopology) • v⟩ :
    (T.suspension ρ).TotalSpace (F := F)) =
    ⟨x.val,ρ (frameChange (T.s (T.index x) x) (T.s i x)) • (ρ a.ofTopology • v)⟩
  rw [map_mul,mul_smul]

def patches (z : Σ i, (T.U i × Deck b) × F) : T.Cover × F :=
  (T.universalDatum.chartLift z.1 z.2.1,z.2.2)

theorem quotient_patches : IsQuotientMap (T.patches (F := F)) := by
  have ho : IsOpenMap (T.patches (F := F)) :=
    isOpenMap_sigma.mpr fun i ↦
      (T.universalDatum.isOpenMap_chartLift (F := Deck b) i).prodMap IsOpenMap.id
  apply ho.isQuotientMap
  · exact continuous_sigma fun i ↦
      ((T.universalDatum.continuous_chartLift i).comp continuous_fst).prodMk continuous_snd
  · rintro ⟨z,v⟩
    obtain ⟨⟨i,x⟩,rfl⟩ := T.universalDatum.gluingMap_surjective z
    exact ⟨⟨i,x,v⟩,rfl⟩

theorem associate_continuous : Continuous (T.associate (F := F) ρ) := by
  rw [T.quotient_patches.continuous_iff]
  apply continuous_sigma
  intro i
  change Continuous (fun p : (T.U i × Deck b) × F ↦ T.associate ρ (T.universalDatum.chartLift i p.1,p.2))
  have e : (fun p : (T.U i × Deck b) × F ↦ T.associate ρ (T.universalDatum.chartLift i p.1,p.2)) =
      fun p ↦ (T.suspension ρ).chartLift i (p.1.1,ρ p.1.2.ofTopology • p.2) :=
    funext fun p ↦ T.associate_chart ρ i p.1.1 p.1.2 p.2
  rw [e]
  have hg : Continuous (fun a : Deck b ↦ ρ a.ofTopology) := continuous_of_discreteTopology
  exact ((T.suspension ρ).continuous_chartLift i).comp
    (continuous_fst.fst.prodMk ((hg.comp continuous_fst.snd).smul continuous_snd))

def sectionMap (z : (T.suspension ρ).ChartSpace (F := F)) : T.Cover × F :=
  (T.universalDatum.chartLift z.1 (z.2.1,1),z.2.2)

theorem associate_quotient : IsQuotientMap (T.associate (F := F) ρ) := by
  have hf : Continuous (T.sectionMap (F := F) ρ) := continuous_sigma fun i ↦
    ((T.universalDatum.continuous_chartLift i).comp
      (continuous_fst.prodMk continuous_const)).prodMk continuous_snd
  refine IsQuotientMap.of_comp hf (T.associate_continuous ρ) ?_
  have he : T.associate ρ ∘ T.sectionMap (F := F) ρ = (T.suspension ρ).gluingMap := by
    funext z
    rcases z with ⟨i,x,v⟩
    change T.associate ρ (T.universalDatum.chartLift i (x,1),v) =
      (T.suspension ρ).chartLift i (x,v)
    rw [T.associate_chart,show (1 : Deck b).ofTopology = 1 from rfl,map_one,one_smul]
  rw [he]
  exact (T.suspension ρ).isQuotientMap_gluingMap

end ANNS.CousinData.Flat.PathAtlas
