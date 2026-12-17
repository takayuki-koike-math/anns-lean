# III.2.15　一般多様体の一点ブローアップ

[第III章](CHAPTER_III.ja.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [English guide](CHAPTER_III.md)

ANNS v1.2 p.407 の後半に対応します。ベクトル空間のモデルと式 (144) は [正則束の演算](BUNDLE_OPERATIONS.ja.md) にあります。参照先は原著の [BM3, §1.2, pp.46–47] です。

```lean
import ANNS.ChapterIII.PointBlowups
open ANNS.ChapterIII.ComplexGeometry
open PointBlowup
```

[実行できる用例](../Examples/PointBlowups.lean) と [公理・依存関係の検査](../Verification/PointBlowupsAudit.lean) を付けました。

## 多様体から始める

`h : IsComplexManifold R` と `hp : h.chart.dimension x = n+1` に対し、`blowup h hp` は ℂ 上の局所環付き空間、`blowdown h hp` はそこから R への射です。次元は中心 x における仮定です。ほかの成分は異次元でもよく、原文どおり中心の局所次元 0 は除外します。

| 目的 | 宣言 |
|---|---|
| 複素多様体と固有全射 | `PointBlowup.manifold` |
| 底空間上の座標独立性 | `PointBlowup.independent` |
| 中心の局所次元 1 で射全体が同型 | `PointBlowup.curve` |

## 座標で計算する

`c : PointBlowup.Center A p n` は p を零に送る許容座標です。`Center.choose` で作れます。以下は `Center` 内の名前です。

- `remark_2_15` は正則性、固有全射、例外超曲面、局所双正則性が破れる点の判定をまとめます。`offIso` は中心外の逆写像を含む双正則同型です。`dimension_at` は点ごとに次元を比較します。
- `exceptionalIso` は座標での射影空間から中心のファイバーへの双正則同型です。`dimensions` がその次元 n と余次元 1 を与えます。n = 0 ではファイバーは一点で、局所双正則性が破れる点はありません。
- `projectivized` はアトラス座標での接空間を使います。`tangentIso` は任意の許容座標に対応し、`tangent_natural` が別の中心座標での同型と整合することを示します。純次元の場合は `nativeIso` と `native_natural` が mathlib の `TangentSpace` の射影化を直接使います。
- `compare` は座標変更に伴う双正則同型です。`compare_proj` と `over_ringed` が射影との可換性を点と層の両方で表します。`compare_comp` は合成則です。中心外の稠密性 `dense` から、底空間上の連続写像としても一意になります（`compare_unique`）。

## 証明の構成

`Patching.Cover` は集合を開部分ごとに異なるモデルと同一視して位相とアトラスを構成します。ここでは中心外と、[モデルの原点ブローアップ](../ANNS/ChapterIII/BlowdownProper.lean) の制限を使います。固有性はモデルでの閉写像性を `local_image` で移し、各ファイバーのコンパクト性と合わせます。

座標変換 g は `PointBlowup.matrix_factor` で g(v) = L(v)v と分解します。Oka 0.64.0 の `Oka.Cartan.hadamard` を成分ごとに使い、積の微分から L(0) = Dg(0) を得ます。`line_factor` と `projective_regular` により、例外因子上で Dg(0) を射影化した写像が正則に貼り合わさります。

ここでは点を中心とする構成を扱います。一般のイデアル層を中心とする構成は p.407 の後続節への予告です。追加の外部仮定はありません。

## 公理検査の読み方

`ClosureAudit` は帰納型から全コンストラクタへの辺を含め、循環を含む依存グラフで使う公理を調べます。`Points.outside` について Lean の `#print axioms` は空集合を返します。グラフ検査では `Points.outside` から `Points`、`Points.above`、`Direction` の経路も含めるため、`propext`、`Classical.choice`、`Quot.sound` が出ます。検査結果の `DIFFERENCE` はこの差を表示しています。両検査とも、許可した 3 公理以外への依存があれば失敗します。

```lean
import ANNS.ChapterIII.BlowupPoints
open ANNS.ChapterIII.ComplexGeometry.PointBlowup
#print axioms Points.outside
#print axioms Points
#print axioms Points.above
#print axioms Direction
```
