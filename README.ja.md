# ANNS Lean

小池貴之の[講義ノート ANNS v1.2](https://tkoike.com/lecture/komaba2026/#notes) の番号から、対応する Lean 4 の定理、仮定、使い方を調べられます。

[English](README.md) · [第I章の番号別早見表](docs/CHAPTER_I_LOOKUP.md) · [証明の範囲と仮定](docs/CHAPTER_I.md) · [検証記録](docs/VERIFICATION.md)

## まず一つの証明を読む

[Mini-Exercise I.9.3（本文 p.201）](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=219) は、複素平面全体で正の調和関数が定数になることを示す問題です。[付録 p.854 の第2解](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=872) は調和共役と Liouville の定理を使います。[Lean の証明](ANNS/ChapterI/PositiveHarmonic.lean) では指数関数を使って有界な整関数を作り、任意の実数を下界にもつ場合まで示します。

```lean
import ANNS.ChapterI.PositiveHarmonic

#check ANNS.OneVariable.mini_exercise_9_3
#check ANNS.OneVariable.harmonic_lower_bound
```

[実際の使用例](Examples/OneSidedLiouville.lean) や、[I.7.37 位相的複素線束の分類](Examples/LineChern.lean)、[I.9.5 Lelong–Poincaré 公式](Examples/LelongPoincare.lean) も参照できます。

## 番号・用語から探す

[早見表](docs/CHAPTER_I_LOOKUP.md) はブラウザのページ内検索で使えます。[検索用 HTML](docs/search.html) は GitHub の **Download raw file** から保存して開いてください。初期表示は英語です。画面上部の「日本語」で表示を切り替えられます。番号、日英の見出し、Lean の宣言名を入力すると、仮定、原文のページ、ソースの該当行、引用例を確認できます。検索はオフラインで動きます。

Python 3.11 以降では、プロジェクト直下で次のコマンドを実行できます。

```sh
python3 scripts/lookup.py I.7.37
python3 scripts/lookup.py I.9.3 --lean
python3 scripts/lookup.py I.Ex.6 --lean
```

## 収録範囲

v0.49.0 は第I章の本文の番号付き236項目と章末7問に対応します。計243項目の内訳はLean検証済み230項目と定義・記号13項目です。mini-exercise 全77問を含みます。各番号の仮定や範囲は[第I章の案内](docs/CHAPTER_I.md)を参照してください。例えば I.7.37 では三角形分割可能性を仮定します。番号のない記述やすべての別証明は対象外です。

第II・III章は作業中です。[全体の集計](docs/coverage-summary.json)では部分対応、未着手、別プロジェクトを区別しています。[今後の作業](docs/ROADMAP.md)もご覧ください。

## ビルドと検証

Git、Elan、Python 3.11 以降を用意し、プロジェクト直下で実行します。Lean 4.37.0-rc1 と mathlib の版は固定しています。[別プロジェクトからの利用例](README.md#build-and-reuse)もあります。

```sh
lake exe cache get
python3 scripts/verify.py
```

## 作成経緯

講義ノート ANNS の著者である小池貴之がこのプロジェクトを企画し、数学的な方針を示しました。OpenAI Codex がノートとその参照文献、著者の指示をもとに Lean コードを生成しました。多くの箇所でノート自体が証明方針の指示となり、個々の証明について著者が改めて詳細を指示せずに形式化が進みました。

本版の作成時点で小池はまだ独力で Lean コードを読めないため、形式化した命題や証明、検証結果については Codex の説明を通じて把握しています。

**Lean検証済み**は、Lean 上の命題に対する証明が検査を通ったことを示します。原文との対応は別途確認が必要です。形式化の過程で補った議論や別証明もあります。相違にお気づきの際は番号と宣言名をお知らせください。

## 引用とライセンス

Takayuki Koike, *ANNS Lean*, v0.49.0 (2026). 引用時にはコミットID、ANNS v1.2 の番号、宣言の完全修飾名を併記してください。[引用情報](CITATION.cff)

Copyright © 2026 Takayuki Koike. ソフトウェアには [Apache License 2.0](LICENSE) を適用します。[第三者の著作物に関する表示](docs/THIRD_PARTY_NOTICES.md)もご覧ください。講義ノートや参考文献の PDF は適用対象外です。
