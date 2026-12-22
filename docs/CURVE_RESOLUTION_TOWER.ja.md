# III.2.72　被約曲線の正規化を点ブローアップの塔に分解

ANNS v1.2, p.442。全点で局所次元が 1 以下の被約複素空間なら、III.2.167 の正規化写像そのものを解消の塔に分解できます。空間のコンパクト性、純次元性、大域的な埋め込みは仮定しません。特異点が無限個の場合も含みます。

```lean
import ANNS.ChapterIII.CurveResolutionTower
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
#check CurveBlowup.Exhaustion.normalization_tower
#check CurveBlowup.Exhaustion.remark_2_72
#check CurveBlowup.Exhaustion.desingularization_input
#check CurveBlowup.FiniteChange.normalization_steps
#check CurveBlowup.compact_singular_2_72
#check StrictBlowup.Coordinates.singular_step
```

## 入口の選び方

| 必要な結果 | 使う定理 |
|---|---|
| 固定した正規化写像と局所有限な塔、単純正規交差、コンパクトな場合の安定性 | `CurveBlowup.Exhaustion.normalization_tower` |
| 解消を一つ取り、特異集合の全逆像の単純正規交差と正則部分上の同型を使う | `CurveBlowup.Exhaustion.remark_2_72` |
| 既存の解消の存在命題の、この空間での結論を取り出す | `CurveBlowup.Exhaustion.desingularization_input` |
| 特異集合がコンパクトな場合に正規化写像を有限列に分解する | `CurveBlowup.FiniteChange.normalization_steps` |
| 任意次元で、指定した特異点を中心とする一段のブローアップの存在と普遍性 | `StrictBlowup.Coordinates.singular_step` |

## 局所有限性を得る手順

1. 特異な一点のブローアップを構成します。局所埋め込みの中で厳密変換を取り、制限された閉部分空間での普遍性を示します。局所射の貼り合わせでは構造層への作用も一致させます。
2. 正規化上の各ファイバーの点での局所環の積を考えます。これは元の点の局所環上の有限加群です。中間空間から引き戻される芽が作る部分加群を `CurveBlowup.level` とします。特異点をブローアップすると、その下の点でこの部分加群が真に大きくなります。昇鎖条件 `CurveBlowup.acc` は mathlib の Noether 加群の定理を使います。
3. コンパクト排尽のうち、まだ特異点の像を含む最も早い段を選びます。各コンパクト集合はもとの特異点を有限個しか含みません。各点の昇鎖の停止から `Exhaustion.cleared` を得て、次の射と正規化からの残りの射の両方が、相対コンパクトな開集合の上でやがて同型になるようにします。特異点が尽きた後の段は恒等射です。
4. 特異集合自体がコンパクトな場合は、同じ塔が大域的に安定します。特異集合の全逆像が単純正規交差になることも曲線の場合の正規化から従います。

[利用例35件](../Examples/CurveResolutionTower.lean) と [公理および依存検査](../Verification/CurveResolutionTowerAudit.lean) を収録しています。接続元は Oka の第235–242分冊です。III.2.167 のほか、[既存の曲線の結果](CURVE_PRINCIPALIZATION.ja.md) と [局所解消の大域化](LOCAL_RESOLUTION_DESCENT.ja.md) を利用します。

[一般の解消](DESINGULARIZATION.ja.md) で引用する [BM1]、[BM2]、[Wl] に対応する存在仮定はこの曲線の定理には必要ありません。高次元での一段の存在から任意次元の解消塔の存在を導く部分は未証明です。
