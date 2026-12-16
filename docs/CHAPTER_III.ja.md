# 第III章　正則関数、局所代数、連接層

[English](CHAPTER_III.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [全体の使い方](../README.ja.md)

今回の範囲は **III.1.24 と III.1.26–45** です。21項目に対応する211宣言を索引に収録しました。III.1.25 と §1 前半はこの範囲に含みません。従来の部分的な結果2件は全章の索引に残しています。

| 内容 | 対応と仮定 | Lean での利用例 |
| --- | --- | --- |
| 球面上のノルム、完備化、固定領域での評価 | [III.1.24、27、28 と式 (113)–(119)](SELECTED_VARIABLES.ja.md) | [SelectedVariables](../Examples/SelectedVariables.lean) |
| Weierstrass の除法・準備定理、Noether 性、一意分解性 | [III.1.26、28–34 と局所代数](LOCAL_ALGEBRA.ja.md) | [LocalAlgebra](../Examples/LocalAlgebra.lean) |
| 関係層、近傍上の共通生成元、岡の第一連接定理 | [III.1.35–41 と Oka の定義の比較](COHERENCE.ja.md) | [FirstCoherence](../Examples/FirstCoherence.lean) |
| 消滅イデアル、行列の核、多項式関係、強 Noether 性 | [III.1.38–45 の証明の依存関係](../Verification/CoherentSheavesAudit.lean) | [CoherentSheaves](../Examples/CoherentSheaves.lean) |

初回はプロジェクトのルートで `lake exe cache get` を実行します。必要な結果だけ試す場合は、次の表から一組を選べます。

| 対象 | 部分ビルド | 利用例の検査 |
| --- | --- | --- |
| III.1.41 | `lake build ANNS.ChapterIII.OkaFirst` | `lake env lean Examples/FirstCoherence.lean` |
| III.1.28–34 | `lake build ANNS.ChapterIII.LocalAlgebra` | `lake env lean Examples/LocalAlgebra.lean` |
| III.1.24, 27 | `lake build ANNS.ChapterIII.SelectedVariables` | `lake env lean Examples/SelectedVariables.lean` |

## 同じ番号に複数の結果がある場合

たとえば III.1.28 では、正則関数の芽に対する除法と、固定した円柱上での商のノルム評価を別々に取り出せます。後者では除数を正規化し、摂動の大きさに条件を置きます。次のコマンドはそれぞれの `import` と `#check` を出力します。

```sh
python3 scripts/lookup.py III.1.28 --lean --match theorem_1_28
python3 scripts/lookup.py III.1.28 --lean --match division_on_cylinder
```

## 岡の定理を利用する箇所

[定義 III.1.36](../ANNS/ChapterIII/CoherentDefinition.lean) では、近傍内のすべての茎を同じ有限組で生成する条件を、有限型と有限自由層からの射の核を使った条件と比較します。[定理 III.1.41](../ANNS/ChapterIII/OkaFirst.lean) はこの同値を介して [Oka の定理](../Oka/FirstCoherence.lean) を適用します。[依存関係の検査](../Verification/FirstCoherenceAudit.lean)では、同値の証明に岡の定理が入らず、III.1.41 の証明には実際に使われることを確認します。III.1.37 は式 (135) と茎での生成など数学的内容を対象にしています。

[III.1.44](../ANNS/ChapterIII/StrongNoetherian.lean) は Oka の有向族に対する停留定理を適用します。コンパクト集合全体に対して、共通の近傍と添字が得られます。III.1.45 では、大域切断の族から、各相対コンパクトな開集合で十分な有限部分族を選べます。

## 収録したソース

必要な Oka 0.64.0 のソースを同じリポジトリの [Oka](../Oka) に独立した名前空間で収めています。[出典記録](CHAPTER_III_SOURCES.json)に直接の import と900ファイルのハッシュを掲載しました。第III章 §2 の一部の背景理論も読み込まれますが、§2 の番号との対応は今後の課題です。[上田理論からの移植記録](OKA_PORTING.ja.md)と[検証記録](VERIFICATION.md)も参照してください。
