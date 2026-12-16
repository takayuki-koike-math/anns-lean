# ANNS v1.2 と Oka 0.64.0 の対応

## 定義 III.1.36 の比較

**二つの定義は同値です。** Lean の定義展開だけで両者が一致するわけではありません。ANNS 側では同じ環の層、同じ加群の層、同じ有限自由層を使用し、仮定と結論を `ANNS.ChapterIII.definition_1_36` の両方向で移せます。基礎空間と各切断の型を `Type` に固定しており、環の可換性は定義の比較に不要です。

| ANNS v1.2 p.384 | Lean で照合した内容 |
|---|---|
| 点の近傍を選び、同じ有限組で近傍の全茎を生成 | `Coherence.LocallyFinitelyGenerated`。各茎での `Submodule.span = ⊤` を局所的な切断の線形結合と同値にし、mathlib の `SheafOfModules.IsFiniteType` へ双方向に変換 |
| 開集合上の任意の有限組 | `Coherence.tupleEquiv`。有限個の切断と `free I ⟶ M.over U` の全射・単射を証明。Oka 側では `Fin q` が添字 |
| 関係層 | `Coherence.Relations`。スライス圏での核を `Opens.sheafOfModulesEquivOver` により開部分空間上へ移す。`relationsOn` が各開集合での係数の組との全単射 |
| 関係層が局所有限生成 | `Coherence.relations_iff` と `Slice.locallyFinitelyGenerated_iff`。スライス上の核の有限型と同値 |
| 環の層を自身上の加群として扱う | `Coherence.CoherentRing` は `SheafOfModules.unit` に上の条件を適用。`Coherence.unitStalk` で係数環の茎と加群の茎も同一視 |

ANNS の定義そのものは p.384 の III.1.36 です。III.1.35 は環と関係の記号の重複についての注意です。関係層の核と茎の説明はその直前の本文に対応します。長さ0の組では、対象の茎が近傍上で全て零であることと生成条件が同値になります。

## II.3.58 を使う箇所

- `GermGeneration.lean` で `germ_hom_smul` を使い、線形結合と芽を取る操作の整合性を示します。
- `RelationStalk.lean` で `kernelStalkIso` を使い、関係層の茎を射の茎の核に移します。`FreeTupleStalk.lean` と `RelationCoordinates.lean` で有限自由層の標準基底を使って、係数の組としてこの核を計算します。切断から来た関係の座標は、もとの各係数の芽です。
- `GenerationEpi.lean` の `remark_1_37` が p.385 の式 (135) です。`epi_iff_surjective_stalkMap` を使い、共通の近傍での生成条件と層の全射性を照合します。持ち上げは各点の近くで得られます。
- `VanishingIdeal.lean` で `mono_iff_injective_stalkMap` を使い、III.1.38 の消滅イデアル層の茎を実際の正則関数の芽の環に埋め込みます。

## 定理 III.1.41

[OkaFirst.lean](../ANNS/ChapterIII/OkaFirst.lean) は `Oka.FirstCoherence` を直接読み込み、`Oka.AnalyticSheaf.oka_first n Ω` に `coherentRing_iff_oka` の逆向きを適用します。Ω は `Fin n → ℂ` の任意の開集合で、連結性・非空性・次元の正値性を仮定しません。次元0の場合も空の開集合を含みます。

`Holomorphic.sections` が各開集合上の切断を普通の正則関数の環と同一視します。関数は開集合の部分型上で等しさを判定し、開集合の外の値には依存しません。`Holomorphic.stalkEquiv` が実際の茎を中心を移動した正則関数の芽の環 `Oka.HolGerm` と同一視します。正則関数の家族から直接始める場合は `theorem_1_41_functions` を使用できます。

## 依存と仮定

mathlib と固定した Oka の定理は Lean の証明項を利用します。この範囲で数学的主張を外部の仮定として追加した箇所はありません。文献番号は ANNS の出典への案内です。原文と Lean で証明の順序が異なる部分があります。

- III.1.39 は Oka の一般の加群の層上の核・余核・拡大に関する証明を利用します。
- III.1.40 は有限直和と任意の切断族への核条件から従います。
- III.1.42 の解析的な次数評価は Oka の多項式関係の定理を使います。III.1.41 は固定版で証明済みの結果を適用しています。
- III.1.44 は Oka のより一般的な有向族の停留定理を、開集合の標準的なアトラスと自明な厚化で具体化します。III.1.45 はその有限部分和版と生成部分層の最小性を利用します。

[FirstCoherenceAudit.lean](../Verification/FirstCoherenceAudit.lean) と [CoherentSheavesAudit.lean](../Verification/CoherentSheavesAudit.lean) では宣言の型・証明本体・定義の本体・帰納型の構成子をたどります。モジュールの import による可視性と、個別定理の証明依存を区別します。定義比較と III.1.39・40・42 は `oka_first` の使用を禁止し、III.1.41 ではその使用を必須にしています。追加した全モジュールの検査では `propext`、`Classical.choice`、`Quot.sound` 以外の公理に到達すると失敗します。
