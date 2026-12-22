# 大沢の延長定理で用いる境界評価と Mini-Exercise III.2.193

[用例](../Examples/OhsawaHartogsEstimates.lean) ・ [依存検査](../Verification/OhsawaHartogsEstimatesAudit.lean) ・ [Oka との対応](OKA_CONNECTIONS.ja.md)

```lean
import ANNS.ChapterIII.OhsawaHartogsEstimates
open ANNS.ChapterIII.Ohsawa ANNS.ChapterIII.Ohsawa.Hartogs
#check exercise_from_192
#check exercise_2_193_i
#check exercise_2_193_ii
#check geometric_estimates
#check extension_of_compact_primitives
```

## III.2.193 (i) と (ii)

ANNS v1.2 p. 533 と Appendix pp. 904–905 の二つの問に対応します。幾何学的な仮定から両方の結論を得るには `exercise_from_192` を使います。定義関数と完備計量は内部で構成します。計量や無限遠の跡の評価を既に持つ場合は、(i) と (ii) を別々に利用できます。

* (i) は `exercise_2_193_i` です。境界側で Levi 跡が正の定数以上になる上に有界な関数から、全域で一様な正の下限をもつ有界な滑らかな関数を作ります。Appendix と同じくコンパクトな内側と境界近くで下限を確保します。貼り合わせには滑らかな上限処理と凸関数の合成を使い、内側での正値性には Greene–Wu と臨界点の実 Hessian の跡の計算を使います。
* (ii) は `exercise_2_193_ii` です。自明束の標準枠の長さを `flat_length` で確認し、重み付き計量で III.2.107 を適用します。最高次数の閉性、計量比較、元の L² 空間への移行を含みます。結論は任意の L² (n,n) 形式 v に対する最大 ∂̄ のグラフ (u,v) と ‖u‖ ≤ C‖v‖ です。

## III.2.192 への接続

第120–130分冊を統合しました。この範囲では、式 (226)–(227) の評価、完備 Kähler 計量、最高次数の解と同一計量上の曲率摂動を得ています。`LeviBoundary` は局所定義関数による滑らかさと接方向の Levi 半正値性を表し、`PositivePoint` は一点に正方向があることを表します。符号付き距離の滑らかさを別に仮定する必要はありません。

`extension_of_compact_primitives` は台付き原始関数の存在を仮定して、正則関数の一意延長と境界の連結性を導きます。`NoCompactComponent` は領域内で取る相対閉包についての条件です。[III.2.192 の証明](OHSAWA_HARTOGS_THEOREM.ja.md) では、台の回収を含めてこの仮定を取り除きます。
