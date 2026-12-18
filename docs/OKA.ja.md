# 岡–Cartan の定理と連接性定理を Lean で使う

[English](OKA.md) · [定理 A・B の例](../Examples/OkaCartan.lean) · [Grauert の例](../Examples/OkaGrauert.lean) · [ソースのハッシュ](OKA_SOURCES.json)

## 導入

[Lean 4.37.0-rc1](../lean-toolchain) を使います。利用先の `lakefile.toml` に以下を追記してください。すでに `anns` があればその `rev` を更新します。Oka を含むため、同名のライブラリを別途追加すると競合します。mathlib の版は [lake-manifest.json](../lake-manifest.json) で確認できます。

```toml
[[require]]
name = "anns"
git = "https://github.com/takayuki-koike-math/anns-lean.git"
rev = "main"
```

次をプロジェクト直下の `Quick.lean` に保存します。

```lean
import Oka.GrauertLocalNormalization

#check Oka.Stein.IsStein.cartan
#check Oka.Stein.Thickening.cartan
#check Oka.Grauert.Normalize.oka_three
#check Oka.Grauert.grauert_hausdorff
```

同じ場所で以下を実行します。版を固定するには、生成した `lake-manifest.json` を保存するか、取得したコミット ID を `main` の代わりに指定します。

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

## 収録範囲と検証

Oka 0.640.0 は、[第III章が使用する917本](CHAPTER_III_SOURCES.json)を変更せずに2,311本を追加します。講義ノートとの対応を掲載した索引は441項目のままです。各定理の仮定と原文との対応には個別の確認が必要です。

Oka 単体で新規 Lake ビルドとオフライン検査が通った版を使いました。全3,228本と集約ファイルのハッシュを照合し、同じソースと依存関係のビルド済みモジュールを利用して集約ファイルを再コンパイルし、上の使用例を検査しました。ANNS と Oka を同時に import した[公理監査](../Verification/AxiomAudit.lean)では ANNS 71,683宣言と Oka 25,994宣言に標準の3公理以外への依存はありませんでした。[v0.55.0 の検証記録](VERIFICATION.md)も参照してください。
