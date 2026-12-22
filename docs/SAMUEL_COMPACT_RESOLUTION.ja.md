# III.2.72　特異集合がコンパクトな任意の被約複素空間の有限解消

[III.2.72 の適用範囲と旧版からの移行](RESOLUTION.ja.md)

```lean
import ANNS.ChapterIII.SamuelCompactResolution
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Marked.Samuel
#check persistsHigh
#check strong_lowering
#check compact_singular_resolution
#check compact_resolution
#check compact_input
#check separated_pieces
#check component_test
#check NaturalTower.Detects.reached
```

ANNS v1.2 p.442 の注意 III.2.72。[定数項の評価](SAMUEL_CONSTANT_GAIN.ja.md)を用いて、[有限個の行を補正](../ANNS/ChapterIII/SamuelHorizontalFinite.lean)し、[飽和後の位数](../ANNS/ChapterIII/SamuelSaturateOrder.lean)を評価します。[残っていた局所条件](../ANNS/ChapterIII/SamuelSaturateThreshold.lean)を証明し、`PersistsHigh` と `StrongLowering` を仮定から外します。

[有限解消](../ANNS/ChapterIII/SamuelSaturateResolution.lean)は、被約複素空間 R と特異集合のコンパクト性だけを入力に取ります。大域的な埋め込み、埋め込み次元の一様上界、特異点の型の指定は不要です。特に R がコンパクトであれば適用できます。[開部分空間と解消塔への変換](../ANNS/ChapterIII/SamuelComponentTest.lean)、[各部分の特異集合がコンパクトな可算開分割](../ANNS/ChapterIII/SamuelComponentPieces.lean)にも使えます。

[自然数で添字付けた塔の必要条件](../ANNS/ChapterIII/NaturalPrefix.lean)は別の主張です。`Detects R K` というコンパクト集合がある場合、真の解析的部分に支えられた有限段の後、一つの滑らかな中心の像で残りの特異点をすべて覆う必要があります。`necessary` は大域的解消を仮定する含意です。[二枚のグラフの例](NATURAL_TOWER_COUNTEREXAMPLE.ja.md)では、この必要条件を使って旧入力の否定を導きます。

[利用例](../Examples/SamuelCompactResolution.lean)と[依存検査](../Verification/SamuelCompactResolutionAudit.lean)を収めました。
