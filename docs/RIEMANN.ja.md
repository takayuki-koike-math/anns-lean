# コンパクト Riemann 面の三角形分割

[English](RIEMANN.md) · [主定理](../ANNS/Riemann/Triangulation.lean#L73) · [利用例](../Examples/RiemannFinite.lean)

コンパクト Hausdorff Riemann 面には有限な位相的三角形分割が存在します。連結性は仮定しません。v0.57.0 で加わったこの補足定理は、番号付き513項目とは別に[日英の検索用 HTML](search.html) で `compact_riemann_triangulable` と検索できます。

```lean
import ANNS.Riemann.Triangulation

open scoped Manifold ContDiff

example (Y : Type*) [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y] [CompactSpace Y] :
    ANNS.SimplicialStars.Triangulable Y :=
  ANNS.Riemann.compact_riemann_triangulable Y
```

プロジェクト直下で次のコマンドを実行すると、利用例まで確認できます。

```sh
lake exe cache get
lake build ANNS.Riemann.Triangulation
lake env lean Examples/RiemannFinite.lean
```

## 結論と適用範囲

[第I章](../ANNS/ChapterI/TriangulatedGoodCover.lean)の `Triangulable Y` は、閉単体が局所有限な抽象単体複体の幾何学的実現と `Y` の間に同相が存在することを表します。[利用例](../Examples/RiemannFinite.lean)では二つの帰結を示します。

- `RiemannExamples.finite_triangulation` はコンパクト性を使い、実際に現れる頂点の集合と単体の集合がともに有限であることを示します。
- `RiemannExamples.finite_good_cover` は頂点の開星状近傍による有限被覆を与えます。一つ以上の被覆要素の共通部分が空でなければ、その共通部分は可縮です。

ここでの構成では、指定された解析的部分集合族との両立性は保証していません。純次元複素多様体で有限個の解析的部分集合に適合する分割は、[III.2.55 の別証明](ASSUMPTIONS.ja.md#real-analytic-triangulation)を参照してください。任意の滑らかな多様体の三角形分割はこの結果の対象外です。

## 証明の概略

1. 座標円板の有限被覆を取り、実解析性から得られる[有限個の臨界値](../ANNS/Riemann/AnalyticLevels.lean)を避けて[半径を選びます](../ANNS/Riemann/ChooseRadii.lean)。どの二つの境界円も交点は有限個で、三つの境界円が同じ点を通ることはありません。
2. [各座標で切断方向を選び](../ANNS/Riemann/SlicingDirection.lean)、隣り合うグラフの間に帯を作ります。端で幅が消える場合も閉包は[閉円板](../ANNS/Riemann/BandDisc.lean)と同相です。これらを曲面に戻すと、内部が互いに交わらず、三面以上が集まる点が有限個になる[円板分割](../ANNS/Riemann/DiscTiling.lean)が得られます。
3. [境界に印を付けて](../ANNS/Riemann/CommonSubdivision.lean)隣り合う面の弧をそろえます。共有する弧を共通の中点で二分し、各半分を円板の中心と結びます。両端点が同じでも異なる弧を中点で区別できます。
4. 曲面上の像が一致することと、全体の単体複体での重心座標が一致することが同値だと示し、[三角形を貼り合わせます](../ANNS/Riemann/FiniteGluing.lean)。
