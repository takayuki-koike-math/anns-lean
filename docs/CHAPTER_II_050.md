# Chapter II　§2 から §3 の Čech コホモロジーまで

ANNS v1.2 に対応する Lean ライブラリの v0.50.0 です。§1 の Siegel は別プロジェクトです。
[番号別早見表](CHAPTER_II_LOOKUP.md)から本文と Appendix のページ、対応する宣言、Lean ファイルの該当行を参照できます。
早見表の「部分」は未証明箇所を含みます。詳細は[全章の索引](THEOREM_INDEX.md)にも記載しました。

## 番号から使う

プロジェクトのルートで次のように実行します。Windows では python3 を python に読み替えられます。
--lean で表示される import と #check は、そのまま Lean ファイルに貼り付けられます。すべての短い引用を[検証用ファイル](../Verification/ChapterIICheck.lean)にまとめています。

~~~sh
python3 scripts/lookup.py II.2.3 --lean
python3 scripts/lookup.py II.3.63 --lean
python3 scripts/lookup.py 'Exercise II.1' --lean
python3 scripts/lookup.py II.Ex.3
python3 scripts/lookup.py '細層'
python3 scripts/lookup.py II.3. --status partial
~~~

[平面上の ∂̄](../Examples/PlaneDolbeault.lean) と [Čech コホモロジー](../Examples/OrderedCechCovers.lean) には、仮定を含む利用例があります。名前空間は ANNS.ChapterII が中心です。

## 実装した範囲

| 本文 | 証明・構成 | 利用例 |
| --- | --- | --- |
| II.2.1–5 | 今回は Mini-Exercise II.2.3。Appendix p.871 が指定する [KUed2] §3 に沿い、Rayleigh 評価、符号の異なる成分の分離、摂動、比の最大値から証明。零固有値の場合の整数解は余因子行列から取り出す。 | [符号と整数解](../Examples/GraphElementaryProof.lean) |
| II.3.1–25 | 反対圏、自然変換、普遍射、極限、圏の有限表示。道の合同関係による商を構成。 | [関手](../Examples/FunctorAndCone.lean) |
| II.3.26–37 | 等化子が存在しない滑らかな多様体の例。両軸の持ち上げと接ベクトルの和で矛盾を導く。積、直和、双積、極限の交換。 | [圏の表示と多様体](../Examples/PresentationsAndSmoothLimits.lean) |
| II.3.38–49 | 加法性、完全性、フィルター余極限、右導来関手。短完全列の同時分解、接続射の自然性、非輪状分解による計算。 | [長完全列](../Examples/ExactnessAndCohomology.lean) ・ [分解の比較](../Examples/AcyclicResolutionComputation.lean) |
| II.3.50–61 | 層条件、茎、層化、エタール空間からの復元。正則関数の指数写像が層の全射でも大域切断では全射にならない例。 | [茎と切断](../Examples/SheafAndGerms.lean) |
| II.3.62–67 | 脆弱層、軟層、細層。閉集合の近傍への延長、非輪状性、係数の制限、Mayer–Vietoris の接続公式。II.3.65 は下記参照。 | [軟層](../Examples/SoftAcyclicity.lean) ・ [被覆の長完全列](../Examples/SheafCoverSequence.lean) |
| II.3.68–74 | 台の族、局所コホモロジー、コンパクト集合の補集合上の帰納極限、コンパクト台の Mayer–Vietoris。II.3.73 は下記参照。 | [台](../Examples/SupportsAndLocalization.lean) ・ [帰納極限](../Examples/CompactComplementSystem.lean) ・ [零延長](../Examples/CompactCover.lean) |
| II.3.75–79 | 順序と重複を許す添字列、交代和の微分、細分の鎖写像とホモトピー、全被覆の帰納極限、Leray 条件、次数 0 の比較。 | [被覆の細分](../Examples/OrderedCechCovers.lean) |

II.3.74 では本文 pp.279–281 の台の族を使い、開集合 W のコンパクト台を X の中で W に含まれるコンパクトな台として扱います。切断では零延長と制限が互いに逆になることを証明し、このモデルで長完全列と自然性、細層分解での接続公式を示しました。別の空間 W 上の制限層の導来関手との比較はここでは扱っていません。

II.3.80 では短完全列の最初の層について Leray 条件から交わり上の持ち上げを作り、全次数で [Čech 接続射](../Examples/CechBoundary.lean) を計算しました。次数 0 と 1 の符号は本文 pp.288–289 の式と照合しました。持ち上げを変えた差が余境界になることと、細分との可換性も証明しました。

## 章末問題と残る比較

* **II.Ex.1** の全 3 問を証明しました。Appendix の定数を含む積分作用素、任意の平面開集合上での層の短完全列、正則関数の層の H¹ と大域 ∂̄ の余核との同型が対象です。(0,1) 形式は大域フレーム d z̄ の係数で表し、II.3.61 の導来関手には局所定数整数環の加群を使います。
* **II.Ex.2** の (ii) は連続対数も存在しないことまで証明しました。(i) の局所対数の差の和は閉じる区間を含めて巻き数の負になり、座標関数では −1 です。この値と導来関手の接続射の評価の同一視が残ります。
* **II.Ex.3** の (i)–(iv) を証明しました。Appendix pp.886–887 の局所補正で元の被覆へ戻し、帰納極限への単射性も示しました。(iii) は二つの開集合の共通部分が二点に分かれる有限空間を使い、零でない類を構成しました。(v) は次数 0 と 1、全次数では Leray 比較を仮定した帰結までです。
* **II.3.65 と II.3.73** は各項の滑らかな加群構造と茎での局所原始元から分解を比較します。Chapter I の微分形式とカレントの具体的な層を代入し、大域切断とコンパクト台切断の複体を照合する段階が残ります。
* **II.3.79** はどの被覆でも次数 0 の比較同型が細分と可換になること、全被覆の帰納極限からの同型を証明しました。正次数での比較射、Leray 被覆およびパラコンパクト Hausdorff 空間での同型は未証明です。**II.3.80** には Čech 接続射と層コホモロジーの接続射との比較が残ります。

## 利用した基盤

[依存関係と移植記録](CHAPTER_II_REUSE.md) にある AxiomMath/Stacks 由来の加群層の余極限、茎、茎の完全性を継続利用しました。II.3.59 の部分層の判定や II.3.63・69 の茎の計算に使っています。別の mathlib 版を必要とする外部プロジェクトを丸ごと import する依存は追加していません。
II.3.76 の細分写像の独立性は mathlib の単体的ホモトピーから鎖ホモトピーへの変換を使い、添字の恒等式から証明しました。II.3.78–79 では mathlib の Sheaf.H' と Sheaf.H を使っています。
未証明の比較定理を公理として登録していません。定理に渡す仮定、対象の表現、部分証明の範囲は各宣言と索引で確認できます。
