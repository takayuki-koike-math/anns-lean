# 岡–Cartan の定理と連接性定理を Lean で使う

[English](OKA.md) · [定理 A・B の例](../Examples/OkaCartan.lean) · [Grauert の例](../Examples/OkaGrauert.lean) · [ソースのハッシュ](OKA_SOURCES.json)

## 導入

[Lean 4.37.0-rc1](../lean-toolchain) を使います。利用先の `lakefile.toml` に以下を追記してください。すでに `anns` があればその `rev` を更新します。Oka を含むため、同名のライブラリを別途追加すると競合します。mathlib の版は [lake-manifest.json](../lake-manifest.json) で確認できます。

```toml
[[require]]
name = "anns"
git = "https://github.com/takayuki-koike-math/anns-lean.git"
rev = "v0.57.0"
```

次をプロジェクト直下の `Quick.lean` に保存します。

```lean
import Oka.GrauertLocalNormalization

#check Oka.Stein.IsStein.cartan
#check Oka.Stein.Thickening.cartan
#check Oka.Grauert.Normalize.oka_three
#check Oka.Grauert.grauert_hausdorff
```

同じ場所で以下を実行します。生成した `lake-manifest.json` を保存してください。Oka 0.640.0 の[先行公開版](https://github.com/takayuki-koike-math/anns-lean/tree/2a9e5f11f6cc0aded3144e4ce6e7743c00db2b62)を再現する場合は、`rev` に `"2a9e5f11f6cc0aded3144e4ce6e7743c00db2b62"` を指定できます。

```sh
lake update anns
lake exe cache get
lake build Oka.GrauertLocalNormalization
lake env lean Quick.lean
```

パッケージ名は `anns`、Lean の import 名は大文字始まりの `Oka` です。上の例に必要な Oka モジュールは801本です。定理 A・B だけを使う場合は [Oka.SteinCartan](../Oka/SteinCartan.lean) をビルドして import してください。すべて使う場合は `lake build Oka` の後に `import Oka` と書きます。

## 定理の選び方

- **岡–Cartan A・B**　Hausdorff、局所コンパクト、σ コンパクトな Stein 空間の連接層に対し、`(H.cartan hF).1` が大域生成、`(H.cartan hF).2 q hq` が加群構造を忘れて得られるアーベル群の層の正次数コホモロジーの消滅を与えます。[両方の使用例](../Examples/OkaCartan.lean)があります。局所的に冪零な厚みをもつ場合は `D.cartan H hM` を使います。切断関手の右導来で述べた消滅には [Oka.DerivedSectionsVanishing](../Oka/DerivedSectionsVanishing.lean) を import して `Oka.Grauert.DerivedSections.stein` を使えます。
- **岡の三つの連接性定理**　ℂⁿ の開集合では `Oka.AnalyticSheaf.oka_first`、[`oka_second`](../Oka/SecondCoherence.lean)、[`oka_third`](../Oka/ThirdCoherence.lean) が使えます。後二者には閉解析部分集合を指定します。被約 Hausdorff 解析空間では [`Normalize.oka_three`](../Oka/GrauertLocalNormalization.lean) が構造層、解析部分集合の消滅イデアル層、空間上の弱正則関数の層の連接性をまとめて返します。同じファイルの `Normalize.of_atlas` と `Normalize.direct_coherent` は正規化とその構造層の順像を扱います。
- **Grauert の連接性定理**　`Oka.Grauert.grauert_hausdorff` は始域と終域が Hausdorff で、アトラスと厚みに適合する固有写像を扱います。局所的に有限個の正則方程式で与える複素空間には[次の形](../Oka/RingedAnalyticTheorem.lean)が使えます。非被約も許し、始域が Hausdorff で写像が固有正則なら、連接層の全次数の高次順像が連接になります。次数零も含め、第二可算性やファイバー次元の上界は仮定しません。台の上で固有性と分離条件を課す形もあります。

```lean
import Oka.RingedAnalyticTheorem

#check Oka.Grauert.Ringed.IsComplexSpace.grauert
#check Oka.Grauert.Ringed.IsComplexSpace.grauert_on_support
```

この例のビルドは `lake build Oka.RingedAnalyticTheorem` です。従来の **v0.55.0** に固定したプロジェクトでも、`import Oka.GrauertTheorem` により A・B、開集合上の三定理、第二可算性を仮定したアトラス版の `Oka.Grauert.grauert` を利用できます。

## ANNS の定義を使う場合

[第III章の案内](CHAPTER_III.ja.md)に、ANNS の複素空間に対する [III.2.163 岡の第二連接定理](../ANNS/ChapterIII/ComplexSecondCoherence.lean)と [III.2.169 Grauert の固有直像定理](../ANNS/ChapterIII/ProperDirectImage.lean)の使い方をまとめています。どちらも非被約空間を扱えます。ANNS の複素空間は Hausdorff 性と第二可算性を仮定し、III.2.169 は II.3.99 の直像関手を使います。岡–Cartan の定理 A・B は上記の Oka モジュールで利用できます。ANNS の III.2.165 との照合は今後の課題です。

## 収録範囲と検証

本版も [Oka 0.640.0 の全3,228モジュール](OKA_SOURCES.json)と集約ファイルをそのまま含みます。[第III章が使用する984本](CHAPTER_III_SOURCES.json)のソースは Oka 0.64.0 と一致します。ANNS の索引は483項目です。形式化した命題の仮定と原文との対応には個別の確認が必要です。

Oka 0.640.0 単体では新規 Lake ビルドとオフライン検査を実施済みです。ANNS と組み合わせた検査については[本版の検証記録](VERIFICATION.md)を参照してください。
