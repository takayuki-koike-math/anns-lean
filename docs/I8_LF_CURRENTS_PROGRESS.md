# I.8.52：LFカレントの立方体計算 — v0.39.0

v0.41.0で一般平坦係数のI.8.52は全体を証明しました。以下は以前の版の記録です。[現在の範囲](I8_CURRENT_COMPARISON_PROGRESS.md)を参照してください。

この文書はv0.39.0の記録です。ここで残作業とした整数次数、微分同相による移送、スカラーの内在的積分との比較はv0.40.0で進みました。[現在の正確な範囲と残作業](I8_CURRENT_COMPARISON_PROGRESS.md)を参照してください。一般の平坦係数に対するI.8.52全体は部分対応です。

ANNS v1.2の印刷ページ170–171、Lemma I.8.52の証明に沿って、**6モジュール・57明示宣言**を追加しました。I.8.46の補正作用素をそのまま用い、LF連続性から転置を構成しています。数学的な外部入力は追加していません。

固定台のベクトル値C∞空間では、全ジェットの一様極限から滑らかな極限を構成し、ジェット写像の像の閉性と完備性を証明しました。固定台間の線形写像は点評価の連続性から閉グラフ定理で連続となります。入力の台を固定したときの共通出力台を証明し、mathlibの局所凸帰納極限の普遍性でLF連続性を得ます。

円柱上のファイバー積分・Thom作用素・補正ホモトピーはすべて、実際のTestFunction空間上の連続複素線形写像です。零次端点を含む転置ホモトピー公式を証明しました。カレントはこのLF試験形式空間のStrongDualであり、v0.38.0の全滑らかな形式の双対とは対象が異なります。

立方体はModel 0 = ℝ⁰、Model (n+1) = ℝ × Model nという再帰的な直積です。試験形式次数pで添字を付けています。p ≠ nの閉カレントには実際の原始を構成し、ANNSの符号付きcurrentDに対する原始も得ました。係数は任意の完備複素ノルム空間を許します。スカラー係数のp = nでは、正規化Thom形式Θへの値T(Θ)と連続反復積分から標準形を構成し、Tが完全であることとT(Θ) = 0の同値を証明しました。実際の核と像による商はp = nでℂ、それ以外で0です。

| API | 内容 |
| --- | --- |
| SmoothVectorSupported.completeSpace | 元の微分半ノルム位相での固定台空間の完備性 |
| VectorTestFunctions.continuous_of_fixedSupport | 共通出力台と評価からLF連続性 |
| CompactCylinder.homotopyCLM / integrateCLM / thomCLM | 実際の連続円柱作用素 |
| CompactCylinder.dual_homotopy_formula / dual_homotopy_zero | 一般カレントの転置公式 |
| CompactCube.current_primitive_off_top | 最高試験形式次数以外の原始 |
| CompactCube.signed_current_primitive_off_top | 符号付きcurrentDに対する原始 |
| CompactCube.top_current_normal_form / top_current_exact_iff | 最高次数の標準形と完全性判定 |
| CompactCube.currentCohomology_off_top / topCurrentCohomologyEquiv | 実際の商コホモロジーの計算 |

接頭辞はすべてANNSです。宣言へのリンクは[I.8.52の索引](THEOREM_INDEX.md#i-8-52)から検索できます。[二次元・三次元の利用例](../Examples/LFCubeCurrents.lean)も収録しました。

**I.8.52全体は部分対応です。** 幾何学的カレント次数q = n − pと負次数端点を一貫して扱う複体、符号付き商との照合、一般の微分同相によるLFカレントの移送、平坦束の自明化・係数比較、内在的な滑らかな形式の積分写像との照合が残ります。スカラーの標準形だけでrank-r平坦束版全体を完成とは数えていません。

**I.8全体も未完了です。** 一般の楕円型・Hodge理論、全体のPoincaré双対性、de Rham/特異ホモロジー比較、既記録の一般多様体・境界の残作業があります。今回新たに完成扱いにしたmini-exercise・章末問題はありません。先行するAppendix準拠の演習実装は変更していません。出典本文、参考文献195件、入力台帳と既存コード・過去の検証記録を保存しています。

[全体検証](VERIFICATION.md)は明示宣言6940件、利用例64件、公理依存16754宣言を対象とします。許可される基礎公理はpropext、Classical.choice、Quot.soundのみです。
