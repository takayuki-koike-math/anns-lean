# III.2.55–56 と配置空間

[第III章](CHAPTER_III.ja.md) · [アフィン部分空間の配置](README-affine.ja.md) · [Lean の用例](../Examples/CurveConfigurations.lean)

## 結果

- 曲線の有限対称積、順序付きの配置空間、順序を忘れた配置空間の三角形分割を構成しました。対称積では点の重複があってよく、対称群の任意の部分群でも同様です。配置空間では `tuples`、`Orbit`、`unorderedSpace` がそのまま使えます。
- 配置空間では指定された解析的部分集合への所属と座標の一致で決まる相対閉集合を、同じ分割の中で同時に部分複体にできます。これは順序を忘れても成り立ちます。例えば「少なくとも一点が解析的部分集合 A に入る」という条件を満たす部分集合が該当します。証明を `Examples/CurveConfigurations.lean` に収めました。
- `theorem_2_55_configuration` は、順序を付けた点列の開領域から 置換による商モデルへ移し、上記の条件で記述できる解析的部分集合族に III.2.55 の結論 `Triangulates` を与えます。領域の補集合も同じ条件で記述できると仮定します。補集合にこの仮定を置かない場合は、[`theorem_2_55_open_configuration`](README-affine.ja.md) を使えます。この範囲では商モデルの周囲空間全体を含む主張です。周囲が純次元複素多様体の場合は、座標条件を使わない [III.2.55 の一般形](CHAPTER_III.ja.md#triangulations)もあります。
- 独立に使える一般論として、任意の局所有限三角形分割での重心細分、部分複体の補集合の三角形分割、有限直積の座標の置換による商の三角形分割があります。補集合では元の全ての部分複体の跡が同時に部分複体になります。コンパクト性や次元の一様な上界は不要です。

## 使い方

```lean
import ANNS.ChapterIII.CurveConfigurations

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

#check curve_symmetric_power
#check ordered_curve_configuration
#check unordered_curve_configuration
#check unordered_curve_cells
#check configuration_cells
#check theorem_2_55_configuration
#check Symmetric.configurations
#check Symmetric.family
#check ANNS.ChapterIII.Triangulations.OnFaces.restrict
#check ANNS.ChapterIII.Triangulations.triangulable_complement
#check ANNS.ChapterIII.Triangulations.ordered_configurations
```

先頭 8 件の完全名には `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.` が付きます。複素曲線は `IsComplexSpace R` と `∀ x, localDim R x ≤ 1` で指定します。`unorderedSpace` の構築にはさらに `Reduced R` を使います。位相的商 `Orbit` の段階では被約性を仮定しません。

## 証明の要点

直積を単調な頂点列で分割すると、座標の入れ替えは単体を単体に移します。同じ単体の中で置換により移り合う頂点は等しくなります。さらに重心細分すると、各新頂点を元の面の軌道でラベル付けしても、新しい単体における頂点集合と重心座標の一致が商での点の一致を特徴付けます。よって重複のある点を含めた商の分割が得られます。

部分複体の補集合では、重心細分で除く部分を頂点集合で指定します。残す頂点の重みの合計で全座標を割ると、各単体の補集合が単体と非負象限の積になります。各非負座標を隣り合う整数頂点の線形補間で表し、各座標の重みを一つの単調な列に合わせます。残す頂点の一つの重みに正の下界がある近傍では整数頂点は有界で、元の分割の局所有限性から新しい分割の局所有限性が従います。最後に、座標の入れ替えで不変な開領域の商を、全体の商における閉集合の補集合と同一視します。

[検証記録](VERIFICATION.md)
