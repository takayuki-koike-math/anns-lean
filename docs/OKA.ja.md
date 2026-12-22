# 岡–Cartan の定理と連接性定理を Lean で使う

[English](OKA.md) · [主な23件](OKA_INDEX.md) · [定理 A・B の例](../Examples/OkaCartan.lean) · [Grauert の例](../Examples/OkaGrauert.lean) · [超コホモロジー](../Examples/OkaHyper.lean) · [全次数の底変換](../Examples/OkaGeneric.lean) · [最高次数の底変換と補間](../Examples/OkaBaseChange.lean) · [ソースのハッシュ](OKA_SOURCES.json)

## 導入

[Lean 4.37.0-rc1](../lean-toolchain) を使います。利用先の `lakefile.toml` に以下を追記してください。すでに `anns` があればその `rev` を更新します。Oka を含むため、同名のライブラリを別途追加すると競合します。mathlib の版は [lake-manifest.json](../lake-manifest.json) で確認できます。

```toml
[[require]]
name = "anns"
git = "https://github.com/takayuki-koike-math/anns-lean.git"
rev = "v0.74.0"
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

パッケージ名は `anns`、Lean の import 名は大文字始まりの `Oka` です。上の例に必要な Oka モジュールは801本です。定理 A・B だけを使う場合は [Oka.SteinCartan](../Oka/SteinCartan.lean) をビルドして import してください。

## 複体の超コホモロジー

Oka 0.1135.0 で加わった次の5件は、v0.60.0 から使える連接層の底変換定理と併用できます。既存の import はそのまま使えます。下の5行の import は、その下の5件の宣言と順に対応します。

```lean
import Oka.HyperGrauert
import Oka.HyperFlatBaseChange
import Oka.HyperSemicontinuity
import Oka.HyperDiscSample
import Oka.HyperArrowOpen

#check Oka.Grauert.Ringed.IsComplexSpace.hyper_grauert
#check Oka.Grauert.AnalyticSpace.Cohomology.flat_hyperChange
#check Oka.Grauert.AnalyticSpace.Cohomology.fibre_jump
#check Oka.Grauert.AnalyticSpace.Cohomology.finite_disc_test
#check Oka.Grauert.AnalyticSpace.Cohomology.derived_failure
```

[**導来順像の連接性**](../Oka/HyperGrauert.lean#L55)　複素空間の間の固有正則写像 `f : X ⟶ Y` で `X` が Hausdorff とします。`hyper_grauert` は下に有界な導来圏の対象 `K` について、各コホモロジー層が連接なら導来順像の各コホモロジー層も連接であることを示します。代表複体の各項に連接性を課す必要はありません。

残る4件では、[複素解析空間](../Oka/AnalyticSpace.lean)の間の正則写像 `f : X ⟶ Y` と、`X` 上の連接層の下に有界な複体 `K` を取ります。各項の台上で `f` が固有とします。

- [**平坦な底変換**](../Oka/HyperFlatBaseChange.lean#L35)　底変換の写像 `Z ⟶ Y` が平坦なら、ファイバー積の図式に対する超コホモロジーの比較射は全次数で同型です。`K` の各項の平坦性は不要です。
- [**次元が跳ぶ集合**](../Oka/HyperSemicontinuity.lean#L67)　各項が底上平坦なら、任意の次数 `n` と非負整数 `r` について、ファイバーの `n` 次超コホモロジーの次元が `r` 以上の点全体は解析的部分集合です。底が非被約でも使えます。

次の2件では、さらに各項の台の像の族が底で局所有限とします。各項の連接性、台上の固有性、この局所有限性を合わせた条件が `ProperTerms` です。

- [**有限個の円板による判定**](../Oka/HyperDiscSample.lean#L71)　`y` 上のファイバーに沿って各項が底上平坦とします。`y` を中心とするすべての正則円板に引き戻した後の特殊化が同型かどうかを、`y` の任意の近傍内に選んだ有限個の円板で判定できます。同じ円板の族が全次数に使えます。元の底上の比較射の同型性は結論に含みません。
- [**射が同型にならない点の集合**](../Oka/HyperArrowOpen.lean#L58)　二つの複体の間の射 `K ⟶ L` を考え、両複体が `ProperTerms` を満たし、各項が底上平坦とします。ファイバーの超コホモロジーに誘導される射が少なくとも一つの次数で同型にならない点全体は、解析的部分集合です。

ANNS リポジトリ直下で[利用例](../Examples/OkaHyper.lean)を実行すると、5件の型と依存する公理を表示し、`hyper_grauert` を適用する例を検査できます。

```sh
lake build Oka.HyperGrauert Oka.HyperFlatBaseChange Oka.HyperSemicontinuity Oka.HyperDiscSample Oka.HyperArrowOpen
lake env lean Examples/OkaHyper.lean
```

## 全次数の底変換

[複素解析空間](../Oka/AnalyticSpace.lean)の間の正則写像 `f : X ⟶ Y` と `X` 上の連接層 `M` を取り、`M` の台上で `f` が固有とします。全次数の高次順像が任意の解析的底変換と可換になる範囲を次の二通りで求められます。

```lean
import Oka.GenericCohomologyTheorem
import Oka.GenericCohomologyPieces
import Oka.GenericCohomologyLayers

#check Oka.Grauert.AnalyticSpace.Cohomology.Generic.generic
#check Oka.Grauert.AnalyticSpace.Cohomology.Generic.strata
#check Oka.Grauert.AnalyticSpace.Cohomology.Generic.on_base
```

- **[稠密開集合上で使う](../Oka/GenericCohomologyTheorem.lean#L47)**　`Y` が被約なら、ある解析的部分集合 `E` を除いた稠密開集合 `U` 上で `M` は底上平坦となり、各 `R^q f_* M` は局所自由です。階数はファイバーのコホモロジー次元に一致します。像が `U` に入る任意の `i : Z ⟶ Y` について標準比較射が全次数で同型になります。`E` は次数 `q` と底変換 `i` に共通です。
- **[各層片に引き戻して使う](../Oka/GenericCohomologyPieces.lean#L36)**　`Y` が非被約でも、`strata` は境界条件を満たす連結な正則層片への分割を与えます。各層片への引き戻しは全点で [`OnBase`](../Oka/GenericCohomologyRestriction.lean#L22) を満たします。[`on_base`](../Oka/GenericCohomologyLayers.lean#L34) により、引き戻した係数層は層片上で平坦となり、その高次順像は局所自由で任意のさらなる底変換と可換です。元の底から各層片へ移る最初の比較射の同型性は結論に含みません。

[利用例](../Examples/OkaGeneric.lean)では両方の比較命題を取り出します。ANNS リポジトリ直下で次を実行してください。

```sh
lake build Oka.GenericCohomologyTheorem Oka.GenericCohomologyPieces Oka.GenericCohomologyLayers
lake build Oka.RelativeFlatnessTheorem Oka.SmoothLocusSingular
lake env lean Examples/OkaGeneric.lean
```

## 最高次数の底変換と補間

Oka 0.750.0 で次の二つの結果が加わりました。ここでの[解析空間](../Oka/AnalyticSpace.lean)は局所コンパクト、Hausdorff、第二可算で、非被約の場合も含みます。`X` 上の連接層 `M` と、その台上で固有な正則写像 `f : X ⟶ Y` を取ります。

```lean
import Oka.TopDegreeUniversal
import Oka.TopDegreeThickInterpolation

#check Oka.Grauert.AnalyticSpace.TopDegree.base_change
#check Oka.Grauert.AnalyticSpace.TopDegree.thick_interpolate
```

- **[最高次数の底変換](../Oka/TopDegreeUniversal.lean)**　正則写像 `k : Z ⟶ Y` による底変換で、射影を `j : X ×_Y Z ⟶ X`、`g : X ×_Y Z ⟶ Z` とします。各 `z ∈ Z` で `dim(Supp M ∩ f⁻¹(k(z))) ≤ q` なら、標準比較射 `k^* R^q f_* M → R^q g_* j^* M` は同型です。平坦性は仮定しません。この次元条件による結論は指定した次数 `q` についてのものです。
- **[無限小ファイバー上の補間](../Oka/TopDegreeThickInterpolation.lean)**　底 `Y` が Stein で、閉離散集合 `E ⊆ Y` の各点で `dim(Supp M ∩ f⁻¹(y)) ≤ q` とします。各点で非負整数 `r(y)` を自由に選びます。`𝔪_y^(r(y)+1)` で切り出した無限小ファイバー上で、`M` の引き戻しを係数とする `q` 次コホモロジー類をそれぞれ指定すると、それらすべてを大域コホモロジー群 `H^q(X,M)` の一つの元で実現できます。

ANNS リポジトリ直下で[利用例](../Examples/OkaBaseChange.lean)を確認できます。

```sh
lake build Oka.TopDegreeUniversal Oka.TopDegreeThickInterpolation
lake env lean Examples/OkaBaseChange.lean
```

ほかに、[`Oka.Grauert.AnalyticSpace.PrincipalParts.changeIso`](../Oka/PrincipalPartsChange.lean) は連接層の相対主部の層が任意の解析的底変換と可換であることを示します。[`Oka.Grauert.Ringed.IsComplexSpace.grauert_dimension`](../Oka/RingedDimensionTheorem.lean) は始域が Hausdorff な固有正則写像について、高次順像の連接性、台の包含関係、局所次元の評価を与えます。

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

[第III章の案内](CHAPTER_III.ja.md)に、ANNS の複素空間に対する [III.2.163 岡の第二連接定理](../ANNS/ChapterIII/ComplexSecondCoherence.lean)と [III.2.169 Grauert の固有直像定理](../ANNS/ChapterIII/ProperDirectImage.lean)の使い方をまとめています。どちらも非被約空間を扱えます。ANNS の複素空間は Hausdorff 性と第二可算性を仮定し、III.2.169 は II.3.99 の直像関手を使います。岡–Cartan の定理 A・B は上記の Oka モジュールで利用できます。ANNS の記法での利用例は[領域版 III.2.162](../Examples/OkaCartanDomains.lean)と[Stein 空間版 III.2.165](../Examples/OkaCartanSpaces.lean)を参照してください。

## 収録範囲と検証

ANNS Lean v0.74.0 では v0.73.0 の [Oka 0.1135.0 全4,276モジュール](OKA_SOURCES.json)をそのまま利用できます。[第III章](CHAPTER_III.ja.md)は152本を直接 import し、依存先を含む2,810本を使います。[集約ファイル](../Oka.lean)は1,211本を直接 import します。第III章で使うモジュールは[対応表](CHAPTER_III_SOURCES.json)を参照してください。各宣言と講義ノートとの対応には、仮定も含めた個別の確認が必要です。

ANNS と組み合わせた検査については[本版の検証記録](VERIFICATION.md)を参照してください。
