# III.2.1–5　複素多様体と構造層

[第III章](CHAPTER_III.ja.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [English guide](CHAPTER_III.md)

ANNS v1.2 の pp.396–399 に対応します。まとめて使うときは `import ANNS.ChapterIII.ComplexManifolds` の後に `open ANNS.ChapterIII.ComplexGeometry` と書きます。必要なファイルだけを読み込む例は `python3 scripts/lookup.py III.2.5 --lean --limit 3` で取り出せます。

## 局所環付き空間から始める

`IsComplexManifold R` は II.3.92 の `LocRingSpC` の対象に課す条件です。Hausdorff 性と第二可算性に加え、各点に式 (138) の同型を要求します。次元を点ごとに選べるので、異なる次元の成分を含められます。

| 使いたいこと | Lean の入口 |
|---|---|
| 定義の展開とアトラスによる特徴付け | `definition_2_1`、`manifold_characterization` |
| チャートでの局所同型と構造層の復元 | `Atlas.ChartModel.chart_iso`、`Reconstruction.iso` |
| 次元の一意性と連結成分での一定性 | `ModeledAt.unique`、`Modeled.dimension_component` |
| 局所切断とその制限 | `Modeled.sections`、`Modeled.section_restrict` |
| 正則写像・双正則写像と射・同型 | `Modeled.mapEquiv`、`Modeled.isoEquiv` |
| 関数の引き戻しと大域切断 | `Modeled.sharp`、`Modeled.functions` |

`Atlas` は各点に一枚のチャートを選び、相互の座標変換の正則性を記録します。`A.Admits` で選択した族と両方向に整合する全チャートを使えます。構造層の復元では II.3.95 の剰余体での値を使い、被覆上の局所表示を貼り合わせて、恒等写像の上の同型を作ります。

純次元の証明 `h : A.Pure n` がある場合、`let := h.charted` で mathlib の `ChartedSpace` を利用できます。`h.complex` と `h.real` が複素・実の多様体構造を与えます。`h.mdifferentiable_iff` は複素微分可能な写像の正則性を Oka.Family の座標関数の定理から導きます。`h.orientedCover` は式 (124) を使って、I.8.19 の積分が要求する実 Jacobian の正値性を保証します。

## 例と次元

* 開部分の構造層は II.3 の制限層と同型です。被覆空間には基底の座標を引き戻し、局所双正則性を満たす任意の構造が同じ極大アトラスを与えることを示します。
* 直線の空間は mathlib の `Projectivization` に I.7.16 の位相を用います。`ProjectiveAtlas.ratios_pivot` が比座標の値、`ProjectiveAtlas.change` が線形同型からの双正則写像です。超平面は商の複素次元が 1 の部分空間で、`ProjectiveAtlas.duality_mk` が代数的双対の直線をその核に移します。有限次元で連続双対と同一視した後の双正則写像は `ProjectiveAtlas.Hyperplane.kernelBiholo` です。
* `Atlas.family` は空積も許す有限直積です。`BundleAtlas.of_chapter_one` は I.7.26 の局所自明化から得られる積座標の変換に正則性を仮定し、全空間の複素構造と射影の正則性を与えます。
* `IsRiemannSurface` は連結な複素曲線です。射影直線の連結性には二点の共通アフィンチャートを使います。

## III.2.5 の依存先

`corollary_2_5` の第一成分は II.3.99 の環の層に関する III.1.36 の連接性です。開埋め込み上での切断の同型は `Patch.window` にあります。III.1.41 と同梱した Oka の `Oka.Transfer.solved` が与える生成元と関係をこの同型で移し、同じ Oka の `kernel_of_solved` で核の有限型性を得ます。

第二成分では元の局所環付き空間の可換環の茎を使います。`forgetStalk_germ` は可換環から環への忘却と茎の比較、`domainStalk_germ` は局所模型と Oka の比較を切断の芽で確認する式です。開埋め込みの茎の同型を合成し、III.1.32・33 で Noether 性、整域性、一意分解性を導きます。次元 0 の同型は `corollary_2_5_zero` にあります。

[12 個の利用例](../Examples/ComplexManifolds.lean) と [証明依存先の検査](../Verification/ComplexManifoldsAudit.lean) を同梱しています。
