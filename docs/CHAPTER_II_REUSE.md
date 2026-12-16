# Chapter II：mathlib・Stacks再利用調査（2026-12-08）

**v0.52.0 の追記**　[証明範囲と出典](CHAPTER_II_052.md)に今回の対応をまとめました。mathlib の層化・随伴・茎・テンソル積・平坦性と、既に取り込んだ Stacks 関連の補題を再利用しました。局所自由層の貼り合わせ、テンソル積と茎の交換、引き戻しの平坦性判定はこのプロジェクト内に証明があります。索引に示す Stacks のタグは原文との照合用です。以下の実装状況は各調査時点の記録です。

**v0.51.0 の追記**　[今回の証明と出典](CHAPTER_II_051.md)に II.3.79 以降の対応をまとめました。以前移植した茎・局所持ち上げの補題を再利用しています。この版では追加の外部依存なしに、固定版 mathlib 上で比較射を構成しました。以下は過去の調査記録です。

**v0.27.0では、II.3.58の茎に関する残りを実装し、命題全体を完成しました。** 固定版mathlibに加え、AxiomMath/Stacksの2ファイルから必要な証明を3モジュールに抽出・移植し、ANNS側のmathlibを変えずに検証しました。II.3.60の単射・全射・局所持ち上げ判定、II.3.62(i)とflabby核を持つ切断列の完全性も進んでいます。Chapter II全体や外部リポジトリ全体の完了を主張するものではありません。

## 実際に取り込んだ結果

| ANNS | 実装と到達範囲 | 残り |
|---|---|---|
| II.3.58 | [SheafModuleCategory](../ANNS/ChapterII/SheafModuleCategory.lean)の圏論的部分に加え、[実際の茎加群](../ANNS/ChapterII/SheafModuleStalks.lean)、[茎の完全性](../ANNS/ChapterII/SheafModuleStalkExactness.lean)、[核・像・余核の比較同型](../ANNS/ChapterII/SheafModuleCriteria.lean)を構成。茎の環に関する線形写像であり、完全性・短完全性を各茎で判定できる。 | 命題はproved。空間・環・加群の台は共通の宇宙に置く。解析的な具体的層との接続は別。 |
| II.3.60 | [SheafModuleCriteria](../ANNS/ChapterII/SheafModuleCriteria.lean)：切断の左完全性に加え、monoと各茎／各開集合の切断の単射性、epiと各茎の全射性／近傍を縮めた局所持ち上げの同値。茎での全単射は同型を判定する。 | 引用されているExercise II.2(ii)の「epiだが大域切断では全射でない」具体例は未実装なので、Remark全体の状態はpartialを維持。 |
| II.3.61 | [SheafCohomology](../ANNS/ChapterII/SheafCohomology.lean)：切断関手の実際の右導来関手として定義。H⁰と切断の自然同型、任意の単射分解による計算、単射対象での正次数消滅。十分な単射対象は仮定として渡さずに導出。 | 前後の説明にある長完全列・一般の非輪状分解による計算は別作業。定義自体は実装済み。 |
| II.3.62(i)／II.3.63(i)の準備 | [FlabbyModuleSheaves](../ANNS/ChapterII/FlabbyModuleSheaves.lean)：実際の制限写像によるflabbyの定義と全射条件の同値、flabby核を持つ短完全列の各開集合上の切断の短完全性、最初の二つがflabbyなら商もflabby。 | soft・fineの定義と非輪状性は残る。II.3.63の正次数消滅自体を証明済みには数えていない。 |
| II.3.114 | [FiniteTupleShrinking](../ANNS/ChapterII/FiniteTupleShrinking.lean)：任意の有限次数の同時縮小。重複添字と次数0を含み、ANNSの `closure (V j) ⊆ U j` をそのまま証明。 | この補題はproved。続くII.3.115以降への応用は残る。 |

II.3.114は、v0.26.0でAppendix pp.797–799に沿って既に証明したMini-Exercise I.3.10の縮小補題から拡張しました。今回も新たな章末問題の完了は計上していません。利用例は [SheafStalks.lean](../Examples/SheafStalks.lean) と [SheafCohomology.lean](../Examples/SheafCohomology.lean)、定理番号検索は [THEOREM_INDEX](THEOREM_INDEX.md) にあります。「認めること」は追加していません。

## 今回確認した外部プロジェクト

[AxiomMath/Stacks](https://github.com/AxiomMath/Stacks) はmathlibとは別の公開Leanリポジトリです。READMEは形式化可能なタグ全体を対象とする大規模成果を掲げていますが、その宣言をこのプロジェクトで独立に全件検証したわけではありません。README自体が、人によるレビューを経た `StacksCore` と、レビュー待ちの `StacksFrontier` を区別し、タグが元の文の一部を表す場合も説明しています。ANNSへ採用するときはLeanの型・前提・結論まで照合します。

調査対象を固定した版：

| 対象 | 固定値 |
|---|---|
| AxiomMath/Stacks commit | `0fda22615cc667db43a1f335ab21abba659c976e`（2026-12-05） |
| 同リポジトリのLean | `4.37.0-rc1` |
| 同リポジトリのmathlib | `6b934b0b2183659763bd0716608b0d4dd9a81cb4` |
| ANNS側のLean | `4.37.0-rc1` |
| ANNS側のmathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

Leanの版は一致していますが、mathlibのcommitは異なります。ANNSの依存関係は変更していません。v0.26.0はソース確認のみでしたが、v0.27.0では次の2ファイルから必要部分を移植し、ANNSの固定版でビルドしました。

- [Modules/Colimits.lean](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Topology/Sheaves/Modules/Colimits.lean)：忘却関手の余極限保存、茎加群・茎写像・関手、茎の余極限保存。ANNSでは [SheafModuleColimits](../ANNS/ChapterII/SheafModuleColimits.lean) と [SheafModuleStalks](../ANNS/ChapterII/SheafModuleStalks.lean) に分割。
- [StalkwiseExactness.lean](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkwiseExactness.lean)：茎の左完全性と、完全性・mono・epi・同型・短完全性の茎による判定。ANNSでは [SheafModuleStalkExactness](../ANNS/ChapterII/SheafModuleStalkExactness.lean)。

変更点は必要部分の抽出、名前空間・import・登録属性の整理などです。外部パッケージ全体はimportしていません。これら3モジュールのビルド成功と、外部リポジトリ全体の検証は区別します。固定commit・blob SHA・使用先は [ソース記録](CHAPTER_II_REUSE_SOURCES.json)、Apache-2.0の表示は [第三者コードの出典](THIRD_PARTY_NOTICES.md) に残しています。

## 外部ソースを確認した候補

すべて上記commitの `StacksFrontier` です。

| ANNSとの関係 | 読んだLeanソース | 判断 |
|---|---|---|
| II.3.58、[Stacks 01DI](https://stacks.math.columbia.edu/tag/01DI) | [ModulesOnRingedSpace](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Homology/Injectives/Sheaf/ModulesOnRingedSpace.lean) | 十分な単射対象の部分は現在のmathlibで足りた。外部ソースはさらに関手的な単射埋め込みを扱う。 |
| II.3.58、01AH | [LimitsAndDirectSums](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Topology/Sheaves/Modules/LimitsAndDirectSums.lean) | 小極限・切断での計算などはmathlibの既存宣言を利用している。今回のANNS実装もmathlibを直接利用。 |
| II.3.58の茎・完全性 | [StalkExactness](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Topology/Sheaves/Modules/StalkExactness.lean) | このファイル全体は未移植。依存先の上記2ファイルから必要な茎の部分だけを抽出してv0.27.0で検証し、II.3.58を完成した。導来圏の台についての付加的結果は取り込んでいない。 |
| II.3.63(i)、flabby層 | [FlasqueModulesAreAcyclic](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Topology/Sheaves/Cohomology/CechAcyclicity/FlasqueModulesAreAcyclic.lean) | `rightAcyclic_evaluation_of_isFlasque` が有力。導来圏・右導来関手に関する明示的な型クラスを実際に構成し、今回の右導来関手APIとの比較が必要。未移植・未ビルド。 |
| II.3.63(ii)、soft層 | [SoftAcyclic](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/SoftAcyclic.lean) | 確認した `rightAcyclic_sections_of_isSoft` は **compact Hausdorff** を要求する。ANNSの **paracompact Hausdorff** の全主張はこれだけでは得られない。ほかのファイルに一般化がないと断言するものではない。 |
| II.3.114、0CY5 | [ShrinkingCover](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Topology/Compact/ShrinkingCover.lean) | 確認した外部定理の包含は `closure (V i) ∩ Z ⊆ U i`。ANNSの完全な閉包包含とは違うため、既存のANNS証明から上表の強い形を実装した。 |
| II.3.75–79の準備 | [OrderedAlternatingComparison](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Topology/Sheaves/Cohomology/Cech/OrderedAlternatingComparison.lean)、[ComplexComparison](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Topology/Sheaves/Cohomology/Cech/ComplexComparison.lean) | ordered・alternating・mathlibのČech複体の比較が、複体の同型／ホモトピー同値として書かれている。添字の線形順序・係数の宇宙条件を含む。これはČechの表示間比較であり、層コホモロジーとのLeray比較そのものとは区別が必要。未移植・未ビルド。 |
| II.3.112–116の次数0の準備 | [CompactSections](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/CompactSections.lean) | コンパクト集合上で局所的に一致する切断を、近傍を縮小して貼り合わせる定理と、茎で述べた版を確認。集合上の点の分離、忘却関手の極限保存などが明示されている。このファイルだけで正次数の近傍コホモロジー比較を済ませたことにはならない。未移植・未ビルド。 |

## 次に照合する順序

1. II.3.60に引用されたExercise II.2(ii)の具体的反例。Appendixの構成を照合する。
2. 単射的な加群層がflabbyであること、今回の切断完全性・商の補題からII.3.63(i)の非輪状性へ進む。既存の単射分解版右導来関手と外部の導来圏版APIの比較も必要。II.3.61前後の長完全列・一般の非輪状分解を続ける。
3. II.3.63(ii–iv)のsoft/fine層。コンパクトからパラコンパクトへの差を埋め、I.8で作った実際の滑らかな切断・カレントとつなぐ。
4. II.3.75–79のČech比較。上表の複体同型・ホモトピー同値をANNSの実際のcochainへ照合し、その後に右導来関手との比較へ進む。
5. II.3.112–116のコンパクト集合の近傍とコホモロジー。数学的な参照先は [Stacks 09V3](https://stacks.math.columbia.edu/tag/09V3)。上表の切断の貼り合わせを基礎とし、正次数の議論を確認する。`CompactSubset/RestrictionVanishing.lean` は検索上の候補で未精査。II.3.114だけは上記のとおり今回完了。

ANNS Chapter IIには、別プロジェクトのSiegel、グラフ・行列、解析的な層の具体例などもあります。スキーム論の形式化が進んだことだけでこれらすべてが自動的に完了するわけではありません。一方、抽象的な層と導来関手の部分を既存成果に任せ、ANNS固有の解析的な対象との接続へ労力を集中できる見込みは十分あります。

## 採用時の扱い

現在のmathlibを直接使い、足りない箇所だけ外部の必要部分を採用します。採用した証明にも元の定理番号・タグ・固定commit・追加前提・使用先を記録し、同じ公理依存監査を通します。今回の配布物には上記3モジュールに移したApache-2.0のコードと出典・ライセンス表示を含みます。元のStacks本文は転載していません。外部READMEの完了宣言をANNSの完了状態に読み替えない方針です。
