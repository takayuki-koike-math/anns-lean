# III.2.72　導関数の変換と消去による定数項の位数評価

[III.2.72 の適用範囲と旧版からの移行](RESOLUTION.ja.md)

```lean
import ANNS.ChapterIII.SamuelConstantGain
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
#check Passage.dilated
#check Dilated.prepared
#check Prepared.pair
#check Prepared.sweep
#check Prepared.raise_coefficients
#check Prepared.gain
```

ANNS v1.2 p.442 の注意 III.2.72。[重み付き近似](SAMUEL_TAYLOR_APPROX.ja.md) を用いて、導関数の列を[変換先へ移し](../ANNS/ChapterIII/SamuelDilationSource.lean)、[打ち切り次数以下の関係式](../ANNS/ChapterIII/SamuelRemainderLow.lean)を持ち上げます。先頭位置が等しい二列の[全次数での消去](../ANNS/ChapterIII/SamuelPairsAll.lean)を基に、[一段の消去](../ANNS/ChapterIII/SamuelEliminateAdvance.lean)と[有限回の消去](../ANNS/ChapterIII/SamuelSuccessiveSweep.lean)を導きます。

[定数項の評価](../ANNS/ChapterIII/SamuelSuccessiveGain.lean)では、`Prepared` の条件の下、生成列の先頭次数の下界を d とします。列 g が指定の部分加群で任意精度に近似でき、次数 n + d + n² 以下の各項が極大イデアルの n 乗に含まれれば、定数項は同じイデアルの n + d 乗に含まれます。この評価を[有限解消の証明](SAMUEL_COMPACT_RESOLUTION.ja.md)に使います。

[利用例](../Examples/SamuelConstantGain.lean) と [依存検査](../Verification/SamuelConstantGainAudit.lean) を収めました。
