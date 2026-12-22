# III.2.72　有限個の階数条件と特異集合がコンパクトな場合の帰着

[III.2.72 の適用範囲と旧版からの移行](RESOLUTION.ja.md)

```lean
import ANNS.ChapterIII.SamuelPersistence
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
#check checks_iff
#check resolve_marker
#check Marker.improves
#check stable_compact
#check analytic_rank
#check choose_bounds
#print PersistsHigh
#check PersistsHigh.finite
```

ANNS v1.2 p.442 の注意 III.2.72。[微分小行列式イデアル](SAMUEL_MINOR_SHEAF.ja.md) による条件を[有限個に制限](../ANNS/ChapterIII/SamuelFiniteIff.lean)し、[一個のマーク付きイデアル](../ANNS/ChapterIII/SamuelMixMarker.lean)に合わせます。[変換後の判定](../ANNS/ChapterIII/SamuelPanelImprove.lean)は、判定条件が外れた点でジェット像の次元列が辞書式に改善することを示します。

[解析集合の減少列の安定性](../ANNS/ChapterIII/SamuelDescendingCompact.lean)、[階数条件の解析性](../ANNS/ChapterIII/SamuelUniformAnalytic.lean) と [コンパクト集合の近くでの一様な有限判定](../ANNS/ChapterIII/SamuelUniformBound.lean) を用いた [帰納法](../ANNS/ChapterIII/SamuelPersistInduction.lean) により、特異集合がコンパクトな被約複素空間の有限解消を [PersistsHigh](../ANNS/ChapterIII/SamuelPersistBasic.lean) に帰着しました。これは例外因子上の局所準同型で、指定の次元列・小行列式条件の下、飽和後のイデアルが極大イデアルの二乗に含まれるという仮定です。この局所命題は[定数項の評価を使う議論](SAMUEL_COMPACT_RESOLUTION.ja.md)で証明します。

[利用例](../Examples/SamuelPersistence.lean) と [依存検査](../Verification/SamuelPersistenceAudit.lean) を収めました。
