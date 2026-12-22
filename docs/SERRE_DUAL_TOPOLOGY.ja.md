# ANNS III.2.132　非コンパクトな場合の六条件、位相に関する外部仮定を解消

`import ANNS.ChapterIII.SerreDualTopology`。名前空間 `ANNS.ChapterIII.SupportDuality`。用例は [SerreDualTopology.lean](../Examples/SerreDualTopology.lean)。

* `stageClass_cover` はコンパクト台付き Dolbeault 群を、各固定台での閉形式の Fréchet 空間からの連続線形写像の像で覆います。`ordinary_schwartz` は通常側の商で、像が閉でない場合にも成立します。
* `iota_lifts B g C D L p q k l` は ι が全射のときの有界な代表元の存在、`iota_open B g C D L p q k l` は両側全射のとき両方向の開写像性です。第147分冊の強連続性、第148・149分冊の単位極集合の持ち上げと転置を使います。
* `six_of_currents B g C D L p q k l hs ho hs' ho'` は `SerreSixConditions` の六条件と同じ結論です。位相は原文の商位相と強双対で、Hausdorff 性を仮定しません。コンパクト性・有限次元性・連続性・開写像性の条件はありません。
* 原文の p+k=n, q+l+1=n の組合せに使うには、(p,q;k,l+1) で `B.supportedCurrent` の全単射と `B.ordinaryCurrent` の全射、(p,q+1;k,l) で前者の全射と後者の全単射を要します。これらは `SerreCurrentBridge` の具体的な写像です。これらの比較は [一般の Serre 双対](SERRE_DUALITY_NONCOMPACT.ja.md) で証明し、q=n も含む `theorem_2_132_bundle` に統合しています。

## 検査と出典

Oka 接続第145–150分冊の 31 モジュールを採用しました。ソースは [接続台帳](oka-connections.json) と照合できます。[依存検査](../Verification/SerreDualTopologyAudit.lean) は六条件に至る証明が実際に使う強位相の連続性・開写像性、固定台と通常側の Schwartz 性までをたどります。従来のコンパクト版は引き続きカレント比較も含めて使用できます。
